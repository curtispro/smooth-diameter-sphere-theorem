#!/usr/bin/env python3
"""Exact coordinate check for the seven-dimensional changing annulus.

At a point use fixed angular coordinates normal for h(u0), with h=I and
angular first derivatives zero there. The coordinates do not move with u.
All tests are polynomial or rational identities in independent jets.
"""

from collections import Counter
from functools import lru_cache
from itertools import combinations, product

import sympy as S

m = 6
I = range(1, m + 1)  # Angular indices. Index 0 is the radial direction.
J = range(0, m + 1)
W = S.Symbol("w", positive=True)
Wp, Wpp, U, Up = S.symbols("ws wss us uss")  # w', w'', u', u''


def d(i, j):
    return int(i == j)


def sym(a, b):
    return f"{min(a,b)}{max(a,b)}"


def hu(i, j):
    return S.Symbol("A" + sym(i, j))


def huu(i, j):
    return S.Symbol("B" + sym(i, j))


def hxu(x, i, j):
    return S.Symbol(f"C{x}_" + sym(i, j))


def hxx(x, y, i, j):
    return S.Symbol("L" + sym(x, y) + "_" + sym(i, j))


@lru_cache(None)
def dg(a, i, j):
    """First derivative ∂ₐ gᵢⱼ for g = ds² + w² h(u(s))."""
    if i * j == 0 or a != 0:
        return 0
    return 2 * W * Wp * d(i, j) + W**2 * U * hu(i, j)


@lru_cache(None)
def ddg(a, b, i, j):
    """Second derivative ∂ₐ ∂ᵦ gᵢⱼ in the same fixed coordinates."""
    if i * j == 0:
        return 0
    if a == 0 and b == 0:
        return (
            2 * (Wp**2 + W * Wpp) * d(i, j)
            + 4 * W * Wp * U * hu(i, j)
            + W**2 * (Up * hu(i, j) + U**2 * huu(i, j))
        )
    if a * b == 0:
        return W**2 * U * hxu(a + b, i, j)
    return W**2 * hxx(a, b, i, j)


@lru_cache(None)
def gamma(i, j, l):
    return (dg(i, j, l) + dg(j, i, l) - dg(l, i, j)) * S.Rational(1, 2)


def coord(i, j, k, l):
    # Convention J(i,j,k,l) = g(R(i,j)l,k), positive diagonal on the sphere.
    linear = (
        ddg(i, l, j, k) - ddg(i, k, j, l)
        - ddg(j, l, i, k) + ddg(j, k, i, l)
    ) / 2
    return linear + sum(
        (gamma(i, l, a) * gamma(j, k, a) - gamma(i, k, a) * gamma(j, l, a))
        / (1 if a == 0 else W**2)
        for a in J
    )


def angular(i, j, k, l):
    return (
        hxx(i, l, j, k) - hxx(i, k, j, l)
        - hxx(j, l, i, k) + hxx(j, k, i, l)
    ) / 2


def shape(i, j):
    return Wp / W * d(i, j) + U * hu(i, j) / 2


def ric(i, k):
    """Entry of the radial curvature operator -S' - S²."""
    # The u-derivative of h^{-1} h_u/2 has a negative square.
    Bt = (huu(i, k) - sum(hu(i, a) * hu(a, k) for a in I)) / 2
    Sp = (Wpp / W - (Wp / W)**2) * d(i, k) + Up * hu(i, k) / 2 + U**2 * Bt
    return -Sp - sum(shape(i, a) * shape(a, k) for a in I)


def pred(i, j, k, l):
    # Each angular vector in the h-unit frame is divided by w for the g-unit frame.
    if j == 0 and l == 0:
        return ric(i, k)
    if j == 0:
        return U * (hxu(k, i, l) - hxu(l, i, k)) / (2 * W)
    if l == 0:
        return pred(k, l, i, j)
    return (
        angular(i, j, k, l) / W**2
        - shape(i, k) * shape(j, l) + shape(i, l) * shape(j, k)
    )


def check():
    pairs = [(i, 0) for i in I] + list(combinations(I, 2))
    counts = Counter()
    for (i, j), (k, l) in product(pairs, repeat=2):
        slots = sum(a != 0 for a in (i, j, k, l))
        err = S.expand(coord(i, j, k, l) / W**slots - pred(i, j, k, l))
        if err != 0:
            raise ArithmeticError((i, j, k, l, err))
        counts[slots] += 1
    if counts != {2: 36, 3: 180, 4: 225}:
        raise RuntimeError(f"Unexpected angular slot counts: {counts}")
    print("Exact full curvature comparison on all 21 x 21 pairs passed", dict(sorted(counts.items())))

    # The entire tilted-plane numerator from coordinate entries, using i=1, j=2.
    x, y = S.symbols("x y")
    Rfull = (
        x**2 * coord(1, 0, 1, 0) / W**2
        + x * y * (coord(1, 0, 1, 2) + coord(1, 2, 1, 0)) / W**3
        + y**2 * coord(1, 2, 1, 2) / W**4
    )
    block = x**2 * ric(1, 1) + 2 * x * y * pred(1, 0, 1, 2) + y**2 * pred(1, 2, 1, 2)
    if S.expand(Rfull - block) != 0:
        raise ArithmeticError("tilted frame")
    print("Tilted frame, including the sign and factor two of the Codazzi term, passed")

    # Chain rule with t'=V t, t''=-k²t, w=λF(t), u=α log(t/t0).
    t, a, V, k, alpha, F, Ft, Ftt = S.symbols("t lambda v k alpha F Ft Ftt", positive=True)
    subs = {
        W: a * F,
        Wp: a * Ft * V * t,
        Wpp: a * (Ftt * V**2 * t**2 - Ft * k**2 * t),
        U: alpha * V,
        Up: -alpha * (k**2 + V**2),
    }
    p = t * Ft / F
    H = -t**2 * Ftt / F
    checked = 0
    for i, j in product(I, repeat=2):
        G = hu(i, j) / 2
        Gsq = sum(hu(i, l) * hu(l, j) for l in I) / 4
        Gdot = huu(i, j) / 2 - 2 * Gsq
        target = (
            V**2 * (H * d(i, j) + alpha * (1 - 2 * p) * G - alpha**2 * (Gdot + Gsq))
            + k**2 * (p * d(i, j) + alpha * G)
        )
        if S.expand(ric(i, j).subs(subs) - target) != 0:
            raise ArithmeticError((i, j))
        checked += 1
    if checked != 36:
        raise RuntimeError(f"Unexpected Riccati entry count: {checked}")
    print("Normalized Riccati formula checked for all 36 angular entries")


if __name__ == "__main__":
    check()
