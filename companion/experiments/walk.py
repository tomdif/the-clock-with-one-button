"""Exact path operators extracted from the UnifiedTheory Weyl and gauge walk audits."""
import itertools
import sympy as s

PAULI = (s.Matrix([[0, 1], [1, 0]]),
         s.Matrix([[0, -s.I], [s.I, 0]]), s.diag(1, -1))
I2 = s.eye(2)
X, Y, Z = PAULI
PLUS = [(I2+p)/2 for p in PAULI]
ROT = [(3*I2-4*s.I*p)/5 for p in PAULI]


def same(a, b):
    difference = a-b
    entries = difference.todok().values() if isinstance(difference, s.SparseMatrix) else difference
    assert all(s.expand(v) == 0 for v in entries), "Exact matrix equality failed"


def clean(a):
    return s.SparseMatrix(a.applyfunc(s.expand))


def kron(a, b):
    return s.SparseMatrix(s.kronecker_product(a, b))


def lattice(length):
    sites = list(itertools.product(range(length), repeat=3))
    index = {x: i for i, x in enumerate(sites)}
    shifts = []
    for axis in range(3):
        shifts.append([index[tuple((x[j]+(j == axis)) % length for j in range(3))]
                       for x in sites])
    return sites, shifts


def diagonal(blocks):
    return s.SparseMatrix(s.diag(*blocks))


def transport(shift, links):
    entries = {}
    for source, dest in enumerate(shift):
        for a in range(2):
            for b in range(2):
                value = links[dest][a, b]
                if value:
                    entries[(2*dest+a, 2*source+b)] = value
    return s.SparseMatrix(2*len(shift), 2*len(shift), entries)



def assemble(shifts, links, temporal):
    transports = [transport(p, l) for p, l in zip(shifts, links)]
    controls = [clean(kron(p, t)+kron(I2-p, t.H)) for p, t in zip(PLUS, transports)]
    spatial = clean(controls[2]*controls[1]*controls[0])
    return clean(kron(I2, diagonal(temporal))*spatial), spatial, transports, controls
