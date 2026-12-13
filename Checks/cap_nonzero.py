#!/usr/bin/env python3
"""Test the cap curvature formulas at 128 seeded integer samples with A ≠ 0.

Use T(i,j,k,l) = <R(X_i, X_j)X_k, X_l>, the group chart
v=(sqrt(1-|z|²),z) and the right Maurer-Cartan trivialization.
Object arrays hold Python integers. All comparisons are exact.
"""

from collections import Counter

import numpy as np

E = np.einsum
I = np.eye(9, dtype=object)
eps = np.array([np.cross(a, b) for a in I[:3, :3] for b in [I[:3, :3]]])


def trial(seed):
    if not __debug__:
        raise RuntimeError("Run with assertions enabled. Remove -O or -OO.")
    rand = np.random.default_rng(seed)

    def rn(*shape):
        return rand.integers(-3, 4, size=shape).astype(object)

    r = int(rand.integers(2, 8))
    dr = np.zeros(9, dtype=object)
    dr[:6] = rn(6)
    hr = rn(6, 6)
    hr += hr.T.copy()
    hr = np.pad(hr, ((0, 3), (0, 3)))
    A = rn(6, 3)
    assert (A != 0).any(), ("zero connection", seed)
    dA = rn(6, 6, 3)
    hA = rn(6, 6, 6, 3)
    hA += hA.swapaxes(0, 1).copy()

    # W maps (X,U) to AX+dv(U)v^{-1}. Form its value and first two derivatives.
    W = np.vstack((A, I[:3, :3]))
    dW = np.zeros((9, 9, 3), dtype=object)
    hW = np.zeros((9, 9, 9, 3), dtype=object)
    dW[:6, :6] = dA
    hW[:6, :6, :6] = hA
    dW[6:, 6:] = eps
    D = I[6:, 6:]
    hW[6:, 6:, 6:] = (
        -E("ij,ab->ijab", D, D) + E("ia,jb->ijab", D, D) + E("ib,ja->ijab", D, D)
    )

    # First and second derivatives of M=rW and of G=g_base+MMᵀ.
    M = r * W
    dM = r * dW + E("i,ab->iab", dr, W)
    hM = r * hW + E("i,jab->ijab", dr, dW) + E("j,iab->ijab", dr, dW) + E("ij,ab->ijab", hr, W)
    dG = E("ak,ibk->iab", M, dM) + E("iak,bk->iab", dM, M)
    hG = (
        E("ak,ijbk->ijab", M, hM) + E("ijak,bk->ijab", hM, M)
        + E("iak,jbk->ijab", dM, dM) + E("jak,ibk->ijab", dM, dM)
    )
    hG[:6, :6, :6, :6] += (
        E("ia,jb->ijab", I, I) + E("ib,ja->ijab", I, I)
    )[:6, :6, :6, :6]

    # Rows of H give X_i=∂ᵢ-Aᵢᵃ∂ₐ and V_a=∂ₐ at the point.
    H = I.copy()
    H[:6, 6:] = -A
    # G11=g+r² AAᵀ, G12=r²A, G22=r²I. Store the inverse scaled by r².
    inv = r * r * H.T @ H
    inv[6:, 6:] += (1 - r * r) * D
    # Lowered Christoffels doubled, coordinate curvature scaled by 4r².
    Gamma = E("ijk->ijk", dG) + E("jik->ijk", dG) - E("kij->ijk", dG)
    T = 2 * r * r * (
        E("ikjl->ijkl", hG) + E("jlik->ijkl", hG)
        - E("iljk->ijkl", hG) - E("jkil->ijkl", hG)
    )
    inner = E("ijm,mn,kln->ijkl", Gamma, inv, Gamma)
    T += E("ikjl->ijkl", inner) - E("jkil->ijkl", inner)
    for _ in range(4):
        T = E("ijkl,ai->jkla", T, H)

    # Compute Ω and DΩ at the point. The final cross product in dOm
    # supplies the adjoint connection term [A_i, Ω_jk].
    Om = dA - dA.swapaxes(0, 1) + 2 * np.cross(A[:, None], A[None, :])
    dOm = hA - hA.swapaxes(1, 2) + 2 * (
        np.cross(dA[:, :, None], A[None, None])
        + np.cross(A[None, :, None], dA[:, None, :])
        + np.cross(A[:, None, None], Om[None])
    )
    H6 = I[:6, :6]
    d = dr[:6]
    c = 2 * eps

    def space_form(g):
        return E("il,jk->ijkl", g, g) - E("ik,jl->ijkl", g, g)

    # Four times the frame formulas, with V_a=r E_a in vertical slots.
    Tbase = 4 * space_form(H6) + r * r * (
        2 * E("ija,kla->ijkl", Om, Om)
        + E("ika,jla->ijkl", Om, Om) - E("jka,ila->ijkl", Om, Om)
    )
    Tvert = 4 * (1 - d @ d) * space_form(D)
    Tiabj = (
        -4 * E("ab,ij->iabj", D, hr[:6, :6]) * r
        + r**4 * E("ikb,jka->iabj", Om, Om) - r * r * E("abd,ijd->iabj", c, Om)
    )
    Tijab = E("jabi->ijab", Tiabj) - E("iabj->ijab", Tiabj)
    TijkA = -2 * r * (
        r * (dOm - dOm.swapaxes(0, 1)) + E("i,jka->ijka", d, Om)
        - E("j,ika->ijka", d, Om) - 2 * E("k,ija->ijka", d, Om)
    )
    Tiabc = 2 * r**3 * (E("k,ab,ikc->iabc", d, D, Om) - E("k,ac,ikb->iabc", d, D, Om))
    labels = ["HHHH", "HHHV", "HHVV", "HVVH", "HVVV", "VVVV"]
    S = {"H": slice(0, 6), "V": slice(6, 9)}
    for label, expected in zip(labels, [Tbase, TijkA, Tijab, Tiabj, Tiabc, r * r * Tvert]):
        piece = T[tuple(S[a] for a in label)]
        diff = expected * r * r - piece
        assert (diff == 0).all(), (label, np.abs(diff).max(), seed, r)
    assert (
        (T == -T.swapaxes(0, 1)).all()
        and (T == -T.swapaxes(2, 3)).all()
        and (T == T.transpose(2, 3, 0, 1)).all()
    )
    return r


if __name__ == "__main__":
    print("SUCCESS by r:", Counter(trial(s) for s in range(128)))
