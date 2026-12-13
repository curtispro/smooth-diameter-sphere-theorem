#!/usr/bin/env python3
"""Compare the entire curvature tensor on a round six-cap times S^3.

Run with Python 3 and SymPy. No external data required.

Take x as the last six coordinates in a unit-sphere chart at the base point,
and v=(sqrt(1-|z|^2), z) in the quaternion fiber near 1. Choose a gauge with
A(0)=0. In these coordinates the connection metric is given by

    G_ij = (g_B)_ij + r^2 <A_i,A_j>
    G_ia = r^2 <A_i, D_a v v^(-1)>
    G_ab = r^2 (g_round)_ab.

All metric derivative entries below are evaluated at x=z=0. The coordinate
curvature formula uses first-kind Christoffel coefficients. The comparison
formula uses the appendix's principal-horizontal and normalized-vertical
frame. Formal variables are the positive value r, its gradient and Hessian,
and the first and second derivatives of A. Only partial-derivative symmetry
is imposed. The final comparison is an exact rational-function identity
test for every ordered pair of increasing index pairs. Its scope begins
with the explicit metric derivatives in dg and ddg.
"""

from collections import Counter
from functools import lru_cache
from itertools import product

from sympy import Rational, Symbol, expand

D = 6
H = range(D)
V = range(3)
ALL = range(D + 3)


def delta(i, j):
    return int(i == j)


def skew(a, b, c):
    """Quaternion cross-product coefficient for a,b,c in 0,1,2."""
    return ((b - a) * (c - a) * (c - b)) // 2


def check():
    r = Symbol("r", positive=True)
    dr = [Symbol(f"r{i}") for i in H]
    hr = [[Symbol(f"r{min(i,j)}{max(i,j)}") for j in H] for i in H]
    # P[i][j][a] = ∂ᵢ Aⱼᵃ and T[i][j][k][a] = ∂ᵢ ∂ⱼ Aₖᵃ.
    P = [[[Symbol(f"P{i}{j}{a}") for a in V] for j in H] for i in H]
    T = [
        [
            [[Symbol(f"T{min(i,j)}{max(i,j)}{k}{a}") for a in V] for k in H]
            for j in H
        ]
        for i in H
    ]

    @lru_cache(None)
    def dg(i, j, k):
        """First derivative ∂ᵢ Gⱼₖ."""
        if j > k:
            return dg(i, k, j)
        if i >= D or k < D:
            return 0
        if j < D:
            return r**2 * P[i][j][k - D]
        return 2 * r * dr[i] * delta(j, k)

    @lru_cache(None)
    def ddg(i, j, k, l):
        """Second derivative ∂ᵢ ∂ⱼ Gₖₗ."""
        if i > j:
            return ddg(j, i, k, l)
        if k > l:
            return ddg(i, j, l, k)
        sphere = delta(i, k) * delta(j, l) + delta(i, l) * delta(j, k)
        if l < D:
            if j >= D:
                return 0
            return sphere + r**2 * sum(
                P[i][k][a] * P[j][l][a] + P[j][k][a] * P[i][l][a]
                for a in V
            )
        if k < D:
            if i >= D:
                return 0
            if j >= D:
                # D_a v v^(-1) = e_a + z × e_a + O(|z|²).
                return r**2 * sum(
                    P[i][k][a] * skew(j - D, l - D, a) for a in V
                )
            return r**2 * T[i][j][k][l - D] + 2 * r * (
                dr[i] * P[j][k][l - D] + dr[j] * P[i][k][l - D]
            )
        if j < D:
            return 2 * (dr[i] * dr[j] + r * hr[i][j]) * delta(k, l)
        return r**2 * sphere

    @lru_cache(None)
    def twice_gamma(i, j, k):
        return dg(i, j, k) + dg(j, i, k) - dg(k, i, j)

    def coordinate_R(i, j, k, l):
        # The inverse coordinate metric is diag(I_6, r^(-2) I_3).
        # Compute 4 r² G(R(∂ᵢ,∂ⱼ) ∂ₖ, ∂ₗ) before final normalization.
        total = 2 * r**2 * (
            ddg(i, k, j, l) - ddg(i, l, j, k)
            - ddg(j, k, i, l) + ddg(j, l, i, k)
        )
        total += sum(
            (r**2 if a < D else 1) * (
                twice_gamma(i, k, a) * twice_gamma(j, l, a)
                - twice_gamma(i, l, a) * twice_gamma(j, k, a)
            )
            for a in ALL
        )
        vertical_count = sum(x >= D for x in (i, j, k, l))
        return total / (4 * r ** (2 + vertical_count))

    def om(i, j, a):
        return P[i][j][a] - P[j][i][a]

    def d_om(i, j, k, a):
        return T[i][j][k][a] - T[i][k][j][a]

    def mixed(i, a, b, j):
        hess = -delta(a, b) * hr[i][j] / r
        quad = r**2 / 4 * sum(om(i, k, b) * om(j, k, a) for k in H)
        bracket = sum(2 * skew(a, b, c) * om(i, j, c) for c in V)
        return hess + quad - Rational(1, 4) * bracket

    def predicted(i, j, k, l):
        """R(i,j,k,l) in the normalized frame for i<j, k<l."""
        # Arrange the pair types as HH, HV, VV by curvature symmetry.
        if (i >= D, j >= D, i, j) > (k >= D, l >= D, k, l):
            return predicted(k, l, i, j)
        if i >= D:
            scale = (1 - sum(x**2 for x in dr)) / r**2
            return scale * (delta(j, k) * delta(i, l) - delta(i, k) * delta(j, l))
        if j >= D:
            a = j - D
            if k < D:
                return -mixed(i, a, l - D, k)
            b, c = k - D, l - D
            return Rational(1, 2) * sum(
                dr[t] * (delta(a, b) * om(i, t, c) - delta(a, c) * om(i, t, b))
                for t in H
            )
        if k >= D:
            return mixed(j, k - D, l - D, i) - mixed(i, k - D, l - D, j)
        if l >= D:
            a = l - D
            return (
                -r / 2 * (d_om(i, j, k, a) - d_om(j, i, k, a))
                - Rational(1, 2) * (dr[i] * om(j, k, a) - dr[j] * om(i, k, a))
                + dr[k] * om(i, j, a)
            )
        return (
            delta(j, k) * delta(i, l) - delta(i, k) * delta(j, l)
            + r**2 / 4 * sum(
                -om(j, k, a) * om(i, l, a)
                + om(i, k, a) * om(j, l, a)
                + 2 * om(i, j, a) * om(k, l, a)
                for a in V
            )
        )

    counts = Counter()
    for i, j, k, l in product(ALL, repeat=4):
        if i >= j or k >= l:
            continue
        difference = expand(coordinate_R(i, j, k, l) - predicted(i, j, k, l))
        if difference != 0:
            raise ArithmeticError(f"Mismatch at {(i, j, k, l)}: {difference}")
        counts[(int(i >= D) + int(j >= D), int(k >= D) + int(l >= D))] += 1
    if sum(counts.values()) != 36**2:
        raise RuntimeError("Unexpected number of tested entries.")
    print(f"{sum(counts.values())} exact curvature entries checked successfully.")
    print("Counts by number of vertical indices in each pair", dict(counts))


if __name__ == "__main__":
    check()
