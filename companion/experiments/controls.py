"""Selected propagation and polarization controls from UnifiedTheory."""
import numpy as np
import sympy as sp

PAULI = np.array([[[0, 1], [1, 0]], [[0, -1j], [1j, 0]], [[1, 0], [0, -1]]])
IDENTITY = np.eye(2)


def vacuum(va, vb, na, nb, mass, shifts=(0, 0)):
    # Congruence by the inverse square root of the two symplectic time densities.
    left = np.tensordot(va, PAULI, axes=1)
    right = np.tensordot(vb, PAULI, axes=1)
    mixing = np.sqrt(na * nb) * mass * IDENTITY
    h = np.block([[na * left + shifts[0] * IDENTITY, mixing],
                  [mixing, -nb * right + shifts[1] * IDENTITY]])
    levels = np.linalg.eigvalsh(h)
    scalar_energy = na * np.hypot(np.linalg.norm(va), mass) + nb * np.hypot(np.linalg.norm(vb), mass)
    return scalar_energy + np.minimum(0, levels).sum()


def spin_projector(direction, sign):
    return (np.eye(2)+sign*np.einsum('...i,ijk->...jk', direction, PAULI))/2


def tilted_symbol(a, k, slope, frame):
    """The Jacobian and Bloch eigenspinors of the native infinite lattice."""
    slope = np.asarray(slope)
    branches = []
    for sign in (1, -1):
        p = np.broadcast_to(a*k, slope.shape).copy()
        for _ in range(256):
            frequency = np.linalg.norm(np.sin(p)@frame.T, axis=-1, keepdims=True)
            next_p = a*k+sign*slope*frequency
            if np.max(abs(next_p-p))<1e-15:
                p = next_p
                break
            p = next_p
        else:
            raise ArithmeticError("Tilted momentum iteration did not converge")
        spin = np.sin(p)@frame.T
        polar = spin/np.linalg.norm(spin, axis=-1, keepdims=True)
        velocity = (polar@frame)*np.cos(p)
        jac = 1-sign*np.sum(slope*velocity, axis=-1)
        branches.append(spin_projector(polar, sign)/jac[..., None, None])
    return sum(branches), branches


def tensor_intensity_loop():
    # Exact coordinate-representation operators on a three-site, two-polarization stencil.
    coordinates = [sp.symbols(f'q{x}a q{x}b') for x in range(3)]
    x, y = coordinates[1]
    intensity = x**2 + y**2
    spring, inertia = 3, 2
    def row(site, f):
        u, v = coordinates[site]
        u1, v1 = coordinates[site + 1]
        def momentum(g):
            return (site - 1) * g + 2 * sp.I * (u * sp.diff(g, v) - v * sp.diff(g, u))
        return sp.expand((-sp.diff(f, u, 2) - sp.diff(f, v, 2) +
                          spring * ((u1 - u)**2 + (v1 - v)**2) * f +
                          momentum(momentum(f)) / inertia) / 2)
    def loop(f):
        return sp.expand(row(0, row(1, f)) - row(1, row(0, f)))
    expected = 2 * spring * (x * (x - coordinates[0][0]) + y * (y - coordinates[0][1]))
    test = x * coordinates[0][1] + y * coordinates[2][0] + 1
    assert sp.expand(loop(intensity * test) - intensity * loop(test) - expected * test) == 0
    print('two-polarization intensity loop: exact polynomial identity on test vector')
