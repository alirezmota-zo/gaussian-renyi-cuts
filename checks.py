#!/usr/bin/env python3
"""Run with Python 3.11+ and NumPy. Deterministic checks on finite examples.

Logs are natural. Walk counts and their rational weights use exact arithmetic.
The loop tail bound covers truncation alone. The sign samples illustrate the
classification of Rényi orders without establishing whole intervals.
"""

from collections import Counter
from decimal import Decimal as D, localcontext
from fractions import Fraction
from itertools import combinations
from math import comb, cos, exp, fsum, log, pi, prod, sqrt

import numpy as np


def subsets(n):
    return [s for k in range(n + 1) for s in combinations(range(n), k)]


def block(M, A):
    return M[np.ix_(A, A)]


def thermal(K, G, A):
    """Thermal ratios from the unsymmetrized product, without determinant formulas."""
    y = np.linalg.eigvals(block(G, A) @ block(K, A))
    assert np.all(np.abs(y.imag) < 1e-12) and np.all(y.real >= 1 - 1e-12)
    v = np.sqrt(np.maximum(1, y.real))
    return (v - 1) / (v + 1)


def check_signed():
    """Dropping entrywise positivity can violate the four-party inequality at two."""
    C = np.array([[1., 1.], [1., -1.]]) / 2
    Z = np.zeros_like(C)
    P = np.block([[Z, C], [C.T, Z]])
    assert np.max(abs(np.linalg.eigvalsh(P))) < 1
    K = np.eye(4) - P
    G = np.linalg.inv(K)

    def entropy(A):
        r = thermal(K, G, A)
        return -log(prod((1-r)**2 / (1-r**2)))

    T2 = fsum(entropy((i,)) for i in range(4)) - fsum(entropy((0, j)) for j in (1, 2, 3))
    assert abs(T2 - log(8/9)) < 1e-13
    print(f"Signed coupling, order 2, T = {T2:.12f}, ln(8/9) = {log(8/9):.12f}")


def check_five_sites():
    P = np.array([[0, 13, 6, 12, 9], [13, 0, 15, 8, 10], [6, 15, 0, 14, 7],
                  [12, 8, 14, 0, 11], [9, 10, 7, 11, 0]]) / 100
    assert np.all(P >= 0) and not P.diagonal().any() and np.array_equal(P, P.T)
    assert np.max(abs(np.linalg.eigvalsh(P))) < 1
    K = np.eye(len(P)) - P
    G, det = np.linalg.inv(K), np.linalg.det
    sets = subsets(len(P))
    weights, entropy, errors, moment_errors = {}, {}, [], []
    for A in sets:
        B = tuple(i for i in range(len(P)) if i not in A)
        r = thermal(K, G, A)
        tr2, tr3 = [prod((1-r)**k / (1-r**k)) for k in (2, 3)]
        H = K.copy()
        H[np.ix_(A, B)] *= .5
        H[np.ix_(B, A)] *= .5
        purity = sqrt(det(K) / (det(block(K, A)) * det(block(K, B))))
        entropy[A] = -np.log(tr2)
        errors.extend([abs(tr2 - purity), abs(tr3 - det(K)/det(H))])
        for n in range(2, 12):
            # Empty-configuration formula at cosine-spaced couplings.
            moment = prod((1-r)**n / (1-r**n))
            prediction = 1.
            for ell in range(1, n):
                H = K.copy()
                H[np.ix_(A, B)] *= abs(cos(pi*ell/n))
                H[np.ix_(B, A)] *= abs(cos(pi*ell/n))
                prediction *= sqrt(det(K)/det(H))
            moment_errors.append(abs(moment - prediction))
        # Invert -log det K_A / 2 = sum of rates for all supports inside A.
        weights[A] = -np.linalg.slogdet(block(K, A))[1]/2 - fsum(
            w for R, w in weights.items() if set(R).issubset(A))
    assert all(w > 0 if len(R) >= 2 else w == 0 for R, w in weights.items())
    for A in sets:
        cut = fsum(w for R, w in weights.items() if 0 < len(set(A) & set(R)) < len(R))
        errors.append(abs(entropy[A] - cut))
    assert max(errors) < 1e-12
    print(f"32 cuts, purity / third moment / crossing mass, max error {max(errors):.2e}")
    assert max(moment_errors) < 1e-12
    print(f"32 cuts, integer moments 2 through 11, max error {max(moment_errors):.2e}")


def check_charges():
    # Root every walk at a specified vertex. Aggregate its three undirected
    # edge traversal counts before applying the independent fair step marks.
    edges, limit = (3, 4, 3), 22
    counts = Counter()

    def visit(root, v, n, used):
        if n and v == root:
            counts[tuple(used)] += 1
        if n < limit:
            for u in (v-1, v+1):
                if 0 <= u < 4:
                    e = min(v, u)
                    used[e] += 1
                    visit(root, u, n+1, used)
                    used[e] -= 1

    for i in range(4):
        visit(i, i, 0, [0, 0, 0])
    P = np.diag(edges, 1) / 20
    P = P + P.T
    K = np.eye(4) - P
    G = np.linalg.inv(K)
    rho = max(abs(np.linalg.eigvalsh(P)))
    # The omitted mass is at most sum_{n>L} 4 rho^n/(2n).
    tail = 2 * rho**(limit+1) / ((limit+1)*(1-rho))
    errors, moment_errors = [], []
    for A in subsets(4):
        r = thermal(K, G, A)
        by_k = Counter()
        for used, multiplicity in counts.items():
            n = sum(used)
            crosses = sum(u for i, u in enumerate(used) if (i in A) != (i+1 in A))
            assert crosses % 2 == 0
            weight = multiplicity * prod(x**u for x, u in zip(edges, used))
            by_k[crosses//2] += Fraction(weight, 2*n*20**n)
        for m in range(1, 5):
            rate = sum(w * 2 * comb(2*k, k-m) / 4**k for k, w in by_k.items() if k >= m)
            errors.append(fsum(r**m)/m - float(rate))
        # A loop crossing 2k times survives attenuation c with probability c^(2k).
        # The probability that no loop is discarded is exp(-sum_k w_k (1-c^(2k))).
        # The product for n-1 independent soups uses the enumerated walks only.
        for n in range(2, 12):
            intensity = fsum(float(w) * (1 - cos(pi*ell/n)**(2*k))
                             for k, w in by_k.items() for ell in range(1, n))
            moment = prod((1-r)**n / (1-r**n))
            error = exp(-intensity) - moment
            assert -1e-14 <= error <= (n-1)*tail + 1e-14
            moment_errors.append(abs(error))
    assert min(errors) >= -1e-15 and max(errors) <= tail + 1e-15
    print(f"16 cuts, moments 2 through 11 via empty discarded-loop soups, "
          f"max error {max(moment_errors):.2e}, tail bound {10*tail:.2e}")
    print(f"{counts.total()} rooted walks, 16 cuts, |charge| = 1..4, "
          f"max error {max(map(abs, errors)):.2e}, tail bound {tail:.2e}")


def witness_modes(s, t):
    # Decimal Gauss-Jordan inverse and direct one- or two-site eigenspectra.
    K = [[D(i == j) for j in range(4)] for i in range(4)]
    for i, p in enumerate((s, t, s)):
        K[i][i+1] = K[i+1][i] = -p
    M = [row + [D(i == j) for j in range(4)] for i, row in enumerate(K)]
    for i in range(4):
        M[i] = [x/M[i][i] for x in M[i]]
        for j in range(4):
            if i != j:
                M[j] = [x-M[j][i]*y for x, y in zip(M[j], M[i])]
    single = [M[i][i+4] for i in range(4)]
    pairs = {}
    for j in [1, 2, 3]:
        a, b, c, d = [sum(M[u][k+4]*K[k][v] for k in (0, j))
                      for u in (0, j) for v in (0, j)]
        gap = ((a-d)**2 + 4*b*c).sqrt()
        pairs[j] = [(a+d-gap)/2, (a+d+gap)/2]
    assert abs(pairs[1][0]-1) < D('1e-70')
    return single, pairs[1][1:], pairs[2], pairs[3]


def check_witnesses():
    def f(y, a):
        n = (y.sqrt()-1)/2
        if a == 1:
            return (1+n)*(1+n).ln() - n*n.ln()
        return ((1+n)**a - n**a).ln()/(a-1)

    with localcontext() as ctx:
        ctx.prec = 85
        t = D('1e-5')
        single, ab, ac, ad = witness_modes(D(2).sqrt()*t, t)
        for a in map(D, ['0.1', '0.5', '1', '1.5', '1.99', '1.99999999', '2']):
            val = sum(f(y, a) for y in single) - sum(f(y, a) for y in ab + ac + ad)
            assert val < 0 if a < 2 else val > 0
            print(f"Weak path t={t}, order {a}, T = {val:.9E}")
        single, ab, ac, _ = witness_modes((D(2)/3).sqrt(), (D(1)/18).sqrt())
        for a in map(D, ['2', '2.00000001', '2.1', '3', '10']):
            val = sum(f(y, a) for y in ab + ac) - sum(f(y, a) for y in single[1:3])
            assert val < 0 if a > 2 else abs(val) < D('1e-70')
            gap = f"{val:.9E}" if a > 2 else "0 (within 1e-70)"
            print(f"Fixed path, order {a}, SSA gap = {gap}")


if __name__ == '__main__':
    print("Rényi order classification on four sites")
    check_witnesses()
    check_signed()
    print("\nPurity, cut weights, integer moments and marked loops")
    check_five_sites()
    check_charges()
