#!/usr/bin/env python3
"""Check the release inventory, run examples and re-elaborate the formal proofs."""
import argparse
import difflib
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
PROOFS = ROOT / "proofs"
STORED = PROOFS / "provenance"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def check(ok, why):
    if not ok:
        raise SystemExit(why)


def match(actual, expected, label):
    if actual != expected:
        raise SystemExit("".join(difflib.unified_diff(
            expected.splitlines(True), actual.splitlines(True), label, "replay")))


def inventory():
    """Topologically sort all local imports. Never load a prior project olean."""
    sources = {}
    config = (ROOT/"lakefile.toml").read_text()
    for directory in [PROOFS, ROOT/"companion", ROOT/"chain"]:
        files = sorted(directory.glob("*.lean"))
        roots = re.search(r'srcDir = "' + directory.name + r'".*?roots = \[(.*?)\]', config, re.S)
        check(roots and sorted(re.findall(r'"(\w+)"', roots[1])) == [p.stem for p in files],
              directory.name + " Lake roots and proof inventory disagree")
        for path in files:
            check(path.stem not in sources, "Duplicate module "+path.stem)
            sources[path.stem] = path.read_text(encoding="utf-8")
    check(set(sources) - {"Chain"} | {"check"} == {p.stem for p in STORED.glob("*.log")},
          "The set of modules and logs disagree")
    order, visiting, external = [], set(), set()
    def visit(name):
        if name in order:
            return
        check(name in sources, f"Unknown local import {name}")
        check(name not in visiting, f"Import cycle at {name}")
        visiting.add(name)
        for imp in re.findall(r"^import (.+)$", sources[name], re.M):
            if imp.startswith("Mathlib."):
                external.add(imp)
            else:
                visit(imp)
        visiting.remove(name)
        order.append(name)
    for name in sources:
        visit(name)
    return [(name, sources[name]) for name in order], sorted(external)


def report(name):
    return ROOT/"chain/replay.txt" if name == "Chain" else STORED/(name+".log")


def validate(modules):
    catalog = ["# Theorem index", "",
               "Each link opens a Lean declaration at its source line. The report for that "
               "module lists the axioms Lean found. Names are grouped in dependency order.",
               "", "[Verification guide](../VERIFY.md) · [Project overview](../README.md)", ""]
    seen = set()
    for name, src in modules:
        check(not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|implemented_by|sorryAx)\b", src),
              f"Review proof placeholder or trust extension in {name}")
        decl = [(i, m[1]) for i, line in enumerate(src.splitlines(), 1)
                if (m := re.match(r"^theorem ([\w.]+)", line))]
        ns = re.search(r"^namespace ([\w.]+)", src, re.M)[1]
        printed = re.findall(r"^#print axioms ([\w.]+)$", src, re.M)
        if name == "Chain":
            # This module groups several namespaces. Its public audit is selective.
            decl += [(i,m[1]) for i, line in enumerate(src.splitlines(), 1)
                     if (m := re.match(r"^def ([\w.]+)", line))]
            audited = []
            for full in printed:
                short = full.split(".")[-1]
                hits = [line for line, d in decl if d == short]
                check(len(hits) == 1, f"Ambiguous theorem link for {full}")
                audited.append((hits[0], full))
            check(len(audited) == 57, "Missing chain reports")
            decl = audited
        else:
            check(decl and [d for _,d in decl] == [n.removeprefix(ns+".") for n in printed],
                  f"Missing or mismatched theorem audit in {name}")
        log = report(name).read_text().splitlines()
        check(len(log) == len(decl), name+" report length")
        path = name+".lean" if (PROOFS/(name+".lean")).exists() else "../companion/"+name+".lean"
        if (ROOT/"chain"/(name+".lean")).is_file():
            path = "../chain/"+name+".lean"
            if name == "Chain":
                catalog += ["## Chain and prime patterns", "", "[Guide and research supplement](../chain/)", ""]
        elif path.startswith("../") and not any(x.startswith("## Research companion") for x in catalog):
            catalog += ["## Research companion", "", "[Applications and limits](../companion/README.md)", ""]
        level = "###" if path.startswith("../") else "##"
        evidence = "../chain/replay.txt" if name == "Chain" else f"provenance/{name}.log"
        catalog += [f"{level} [{name}]({path})", "", f"[Axiom report]({evidence})", ""]
        for (num, d), line in zip(decl, log):
            full = d if name == "Chain" else ns+"."+d
            check(full not in seen, f"Duplicate declaration {full}")
            seen.add(full)
            if line != f"'{full}' does not depend on any axioms":
                m = re.fullmatch(r"'"+re.escape(full)+r"' depends on axioms: \[([^]]*)\]", line)
                check(m and set(m[1].split(", ")) <= ALLOWED, line)
            catalog.append(f"- [`{full}`]({path}#L{num})")
        catalog.append("")
    print(f"{len(modules)} modules, {len(seen)} stored axiom reports checked.", flush=True)
    return "\n".join(catalog)


def manifest():
    paths = [ROOT/p for p in ("lean-toolchain", "lakefile.toml", "lake-manifest.json",
                              "proofs/check.py", "scripts/verify.py", "scripts/check_film.py", "docs/mark.svg")]
    for ext in ("*.html", "*.css", "*.js"):
        paths += list((ROOT/"docs").glob(ext))
    paths += list(PROOFS.glob("*.lean")) + list(STORED.glob("*.log")) + [p for p in (ROOT/"docs/media").rglob("*") if p.is_file()]
    for ext in ("*.lean", "experiments/*.py", "experiments/requirements.txt",
                "sphere/*.py", "sphere/*.json", "data/*.json"):
        paths += list((ROOT/"companion").glob(ext))
    for ext in ("*.lean", "*.py", "*.sh", "replay.txt"):
        paths += list((ROOT/"chain").rglob(ext))
    rows = []
    for p in sorted(paths):
        with p.open("rb") as stream:
            digest = hashlib.sha256()
            for block in iter(lambda: stream.read(1<<20), b""):
                digest.update(block)
        rows.append(f"{digest.hexdigest()}  {p.relative_to(ROOT).as_posix()}\n")
    return "".join(rows)


def replay(modules, imports, separate):
    lean = os.environ.get("LEAN_BIN", "lean")
    deps = os.environ.get("DEPS")
    if not deps:
        raw = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], text=True)
        deps = os.pathsep.join(str(Path(d).resolve()) for d in raw.strip().split(os.pathsep) if d)
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    print(version, flush=True)
    check("version 4.34.1," in version, "This release requires Lean v4.34.1")
    # A temporary directory, including a local toolchain file, keeps editor builds out.
    with tempfile.TemporaryDirectory(prefix="one-button-") as td:
        base = Path(td)
        (base/"lean-toolchain").write_bytes((ROOT/"lean-toolchain").read_bytes())
        env = dict(os.environ, LEAN_PATH=td+os.pathsep+deps)
        def run(target, text, expected):
            (base/target).write_text(text, encoding="utf-8")
            args = [lean, "-j4", "-DwarningAsError=true"]
            if separate:
                args += ["-o", target[:-5]+".olean"]
            result = subprocess.run(args+[target], cwd=base, env=env,
                                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
            check(result.returncode == 0, result.stdout)
            match(result.stdout, expected, target)
        parts = ["import "+n for n in imports]
        logs = []
        for name, src in modules:
            log = report(name).read_text()
            if separate:
                print(f"Checking {name}", flush=True)
                run(name+".lean", src, log)
            else:
                body = [line for line in src.splitlines() if not line.startswith("import ")]
                if name == "Chain":
                    parts.extend(["", "-- Chain.lean", "section", *body, "end"])
                else:
                    check(body.count("noncomputable section")==1, "Section mismatch in "+name)
                    parts.extend(["", "-- "+name+".lean", "section", *body, "end", "end"])
                logs.append(log)
        if not separate:
            run("Replay.lean", "\n".join(parts)+"\n", "".join(logs))
    print("Lean replay passed. All axiom reports matched.")


if __name__ == "__main__":
    os.chdir(ROOT)
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--audit-only", action="store_true", help="Skip Lean, check stored evidence and exact examples")
    group.add_argument("--separate", action="store_true", help="Recompile each file and compare individual reports")
    group.add_argument("--update-index", action="store_true", help="Rewrite index and checksum inventory only")
    group.add_argument("--cache", action="store_true", help="Fetch only the necessary Mathlib cache")
    opts = parser.parse_args()
    modules, imports = inventory()
    if opts.cache:
        subprocess.run(["lake", "exe", "cache", "get", *imports], check=True)
        sys.exit(0)
    catalog = validate(modules)
    for out, contents in ((PROOFS/"INDEX.md", catalog), (ROOT/"SHA256SUMS", manifest())):
        if opts.update_index:
            out.write_text(contents, encoding="utf-8")
        else:
            match(contents, out.read_text(encoding="utf-8"), out.name)
    if opts.update_index:
        sys.exit(0)
    match(subprocess.check_output([sys.executable, "-B", str(PROOFS/"check.py")], text=True),
          (STORED/"check.log").read_text(), "check.log")
    for folder in ("IncidenceReadout", "BranchContact", "Depth"):
        base = ROOT/"chain"/"research"/folder
        checks = subprocess.check_output([sys.executable, "-B", str(base/"check.py")], text=True)
        check(bool(checks.strip()) and (base/"replay.txt").read_text().endswith(checks),
              "Unexpected output for "+folder)
    print("Finite incidence, alignment, prime profiles, dial counts and error controls matched.", flush=True)
    subprocess.run([sys.executable, "-B", str(ROOT/"scripts/check_film.py")], check=True)
    sphere = ROOT/"companion"/"sphere"
    match(subprocess.check_output([sys.executable, "-B", str(sphere/"certify.py")], text=True),
          (sphere/"certificate.json").read_text(), "certificate.json")
    print("File hashes, exact examples and sphere certificate matched.", flush=True)
    if not opts.audit_only:
        replay(modules, imports, opts.separate)
