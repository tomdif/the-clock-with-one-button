#!/bin/bash
# Use the matching external arithmetic build. No archive code is fetched.
set -eu
here=$(cd "$(dirname "$0")/IncidenceReadout" && pwd)
: "${LEAN_PATH:?Set LEAN_PATH to the compiled arithmetic and Mathlib dependencies first}"
LEAN_BIN="${LEAN_BIN:-lean}"
tmp=$(mktemp -d)
trap 'rm -r "$tmp"' EXIT
export LEAN_PATH="$tmp:$LEAN_PATH"
"$LEAN_BIN" --version
cd "$here"
compile() (
  m="$1"
  case "$m" in
    ContactTower|Profile|ButtonProfile|ButtonDepth|ButtonOrder) cd "$here/../Depth" ;;
    Witness|Normal|Bridge|Coins) cd "$here/../ClockWitness" ;;
    Transport|Cutoff|Readings|Scale|Center|Change|Edges|Recovery|IntegerLine|Recursion|Neighbors|Release) cd "$here/../BranchContact" ;;
  esac
  if ! "$LEAN_BIN" -j4 -DwarningAsError=true -o "$tmp/$m.olean" "$m.lean" > "$tmp/$m.log" 2>&1; then
    cat "$tmp/$m.log"
    exit 1
  fi
  python3 -B - "$m" "$tmp/$m.log" <<'PY'
import sys
from pathlib import Path
m,log=sys.argv[1:]
expected=[row.split()[-1] for row in Path(m+'.lean').read_text().splitlines() if row.startswith('#print axioms ')]
out=Path(log).read_text().splitlines()
if not expected or len(out)!=len(expected):
    raise SystemExit('Unexpected output for '+m+' '+repr(out))
for name,line in zip(expected,out):
    if line not in (f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]",
                    f"'{name}' depends on axioms: [propext, Quot.sound]",
                    f"'{name}' does not depend on any axioms"):
        raise SystemExit(line)
PY
)
batch() {
  pids=""
  for m in "$@"; do compile "$m" & pids="$pids $!"; done
  failed=0
  for pid in $pids; do wait "$pid" || failed=1; done
  test "$failed" = 0
  for m in "$@"; do cat "$tmp/$m.log"; done
}
depth() {
  batch ContactTower
  batch Profile
  batch ButtonProfile
  batch ButtonDepth
  batch ButtonOrder
  python3 -B "$here/../Depth/check.py"
}
if [ "${1:-}" = "--depth-only" ]; then
  depth
  exit 0
fi
batch Witness Normal IntegerLine
batch Bridge Cutoff Recursion
batch Coins
batch Transport
batch Readings
batch Center Change Edges
batch Scale
batch Recovery
batch Neighbors
batch Release
batch GraphCut Decoding Cycle
batch Gap Images Alignment
batch IntervalScore Shadows Translations
batch Ordinal Erasure Levels
batch Misalignment
batch Synthesis
python3 -B check.py
depth
