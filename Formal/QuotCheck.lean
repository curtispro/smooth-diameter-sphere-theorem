import Formal.SliceChart

/-!
# Horizontal curvature in local submersion coordinates

For a projection P and a smoothly varying lift L, only the right-inverse
and metric adjoint identities are used. The connection coefficients satisfy
the first derivative metric equations. The calculation does not assume
a bracket lemma, a curvature comparison, or invertibility of an orbit
block. The model works on a neighborhood in any normed coordinate space.
-/

noncomputable section
open Filter Topology
namespace Diameter.QuotCheck
open SliceChart (Form Coeff)
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The four maps are the two metrics and their symmetric connection
coefficients. P is a submersion, L lifts vectors from its target. -/
structure Charts (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] where
  P : E → F
  L : E → F →L[ℝ] E
  g : E → Form E
  h : F → Form F
  D : E → Coeff E
  C : F → Coeff F

/-- In commuting coordinates. -/
def curvature (C : E → Coeff E) (p U V W : E) :=
  fderiv ℝ C p U V W + C p U (C p V W) -
  (fderiv ℝ C p V U W + C p V (C p U W))

namespace Charts
variable {c : Charts E F} {p : E}

structure EquationsAt (c : Charts E F) (p : E) : Prop where
  P2 : ContDiffAt ℝ 2 c.P p
  L1 : DifferentiableAt ℝ c.L p
  g1 : DifferentiableAt ℝ c.g p
  h1 : DifferentiableAt ℝ c.h (c.P p)
  symG : ∀ U V, c.g p U V = c.g p V U
  posG : ∀ U, U ≠ 0 → 0 < c.g p U U
  symH : ∀ X Y, c.h (c.P p) X Y = c.h (c.P p) Y X
  symD : ∀ U V, c.D p U V = c.D p V U
  symC : ∀ X Y, c.C (c.P p) X Y = c.C (c.P p) Y X
  metG : ∀ U V W, fderiv ℝ c.g p U V W =
    c.g p (c.D p U V) W + c.g p V (c.D p U W)
  metH : ∀ X Y Z, fderiv ℝ c.h (c.P p) X Y Z =
    c.h (c.P p) (c.C (c.P p) X Y) Z + c.h (c.P p) Y (c.C (c.P p) X Z)
  proj : ∀ X, fderiv ℝ c.P p (c.L p X) = X
  dual : ∀ U X, c.g p U (c.L p X) = c.h (c.P p) (fderiv ℝ c.P p U) X

def Compatible (c : Charts E F) (p : E) : Prop :=
  ∀ᶠ q in 𝓝 p, c.EquationsAt q

def N (c : Charts E F) (p U : E) (Z : F) :=
  fderiv ℝ c.L p U Z + c.D p U (c.L p Z)

def B (c : Charts E F) (p : E) (X Y : F) :=
  c.N p (c.L p X) Y

def A (c : Charts E F) (p : E) (U : E) (Z : F) :=
  c.N p U Z - c.L p (c.C (c.P p) (fderiv ℝ c.P p U) Z)

def Q (c : Charts E F) (p : E) (X Y : F) :=
  c.A p (c.L p X) Y

namespace Compatible
variable (e : c.Compatible p)
include e

theorem eqs : c.EquationsAt p := e.self_of_nhds

theorem lift_inner (X Y : F) :
    c.g p (c.L p X) (c.L p Y) = c.h (c.P p) X Y := by
  rw [e.eqs.dual, e.eqs.proj]

theorem formula (X Y : F) :
    c.Q p X Y = c.B p X Y - c.L p (c.C (c.P p) X Y) := by
  rw [Q,A,e.eqs.proj,B]

/-- Differentiating the adjoint formula gives the Hessian of the
projection paired with a base vector. -/
theorem hess (U V : E) (Y : F) :
    c.g p V (c.A p U Y) =
      c.h (c.P p) (fderiv ℝ (fderiv ℝ c.P) p U V) Y +
      c.h (c.P p) (c.C (c.P p) (fderiv ℝ c.P p U) (fderiv ℝ c.P p V)) Y -
      c.h (c.P p) (fderiv ℝ c.P p (c.D p U V)) Y := by
  have h := e.eqs
  have hv := hasFDerivAt_const V p (𝕜 := ℝ)
  have hy := hasFDerivAt_const Y p (𝕜 := ℝ)
  have hp := (h.P2.differentiableAt one_le_two).hasFDerivAt
  have hp' := ((h.P2.fderiv_right (m := 1) le_rfl).differentiableAt le_rfl).hasFDerivAt
  have rg : HasFDerivAt c.g (fderiv ℝ c.g p) p := DifferentiableAt.hasFDerivAt (f := c.g) (𝕜 := ℝ) h.g1
  have rl : HasFDerivAt c.L (fderiv ℝ c.L p) p := DifferentiableAt.hasFDerivAt (f := c.L) (𝕜 := ℝ) h.L1
  have hg := (rg.clm_apply (𝕜 := ℝ) (E := E) (G := E) (H := E →L[ℝ] ℝ) hv).clm_apply (𝕜 := ℝ) (E := E) (G := E) (H := ℝ) (rl.clm_apply (𝕜 := ℝ) (E := E) (G := F) (H := E) hy)
  have rh : HasFDerivAt c.h (fderiv ℝ c.h (c.P p)) (c.P p) := DifferentiableAt.hasFDerivAt (f := c.h) (𝕜 := ℝ) h.h1
  have hh := ((rh.comp p hp).clm_apply (𝕜 := ℝ) (E := E) (G := F) (H := F →L[ℝ] ℝ) (hp'.clm_apply hv)).clm_apply (𝕜 := ℝ) (E := E) (G := F) (H := ℝ) hy
  have he : (fun q => c.g q V (c.L q Y)) =ᶠ[𝓝 p]
      (fun q => c.h (c.P q) (fderiv ℝ c.P q V) Y) :=
    e.mono fun _ hq => hq.dual V Y
  have hd := congrArg (fun T : E →L[ℝ] ℝ => T U) he.fderiv_eq
  simp only [Function.comp_apply] at hh
  rw [hg.fderiv, hh.fderiv] at hd
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.zero_apply, map_zero,
    zero_add, h.metG, h.metH, h.dual] at hd
  simp only [A, N, map_add, map_sub, h.dual]
  linarith only [hd]

theorem exchange (U V : E) (Y : F) :
    c.g p V (c.A p U Y) = c.g p U (c.A p V Y) := by
  rw [e.hess, e.hess, (e.eqs.P2.isSymmSndFDerivAt (by simp)).eq U V,
    e.eqs.symD U V, e.eqs.symC _ (fderiv ℝ c.P p V)]

theorem skew (U : E) (X Y : F) :
    c.g p (c.L p X) (c.A p U Y) + c.g p (c.L p Y) (c.A p U X) = 0 := by
  have h := e.eqs
  have hx := hasFDerivAt_const X p (𝕜 := ℝ)
  have hy := hasFDerivAt_const Y p (𝕜 := ℝ)
  have hp := (h.P2.differentiableAt one_le_two).hasFDerivAt
  have rg : HasFDerivAt c.g (fderiv ℝ c.g p) p := DifferentiableAt.hasFDerivAt (f := c.g) (𝕜 := ℝ) h.g1
  have rl : HasFDerivAt c.L (fderiv ℝ c.L p) p := DifferentiableAt.hasFDerivAt (f := c.L) (𝕜 := ℝ) h.L1
  have hg := (rg.clm_apply (𝕜 := ℝ) (E := E) (G := E) (H := E →L[ℝ] ℝ) (rl.clm_apply (𝕜 := ℝ) (E := E) (G := F) (H := E) hx)).clm_apply (𝕜 := ℝ) (E := E) (G := E) (H := ℝ)
    (rl.clm_apply (𝕜 := ℝ) (E := E) (G := F) (H := E) hy)
  have rh : HasFDerivAt c.h (fderiv ℝ c.h (c.P p)) (c.P p) := DifferentiableAt.hasFDerivAt (f := c.h) (𝕜 := ℝ) h.h1
  have hh := ((rh.comp p hp).clm_apply (𝕜 := ℝ) (E := E) (G := F) (H := F →L[ℝ] ℝ) hx).clm_apply (𝕜 := ℝ) (E := E) (G := F) (H := ℝ) hy
  have he : (fun q => c.g q (c.L q X) (c.L q Y)) =ᶠ[𝓝 p]
      (fun q => c.h (c.P q) X Y) := by
    filter_upwards [e] with q hq
    rw [hq.dual, hq.proj]
  have hd := congrArg (fun T : E →L[ℝ] ℝ => T U) he.fderiv_eq
  simp only [Function.comp_apply] at hh
  rw [hg.fderiv, hh.fderiv] at hd
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.zero_apply, map_zero,
    zero_add, h.metG, h.metH] at hd
  simp only [A, N, map_add, map_sub, e.lift_inner]
  rw [h.symG (c.L p Y) (fderiv ℝ c.L p U X), h.symG (c.L p Y) (c.D p U (c.L p X)),
    h.symH Y (c.C (c.P p) (fderiv ℝ c.P p U) X)]
  linarith only [hd]

theorem antisymm (X Y : F) :
    c.Q p X Y = -c.Q p Y X := by
  have h (U : E) : c.g p U (c.Q p X Y + c.Q p Y X) = 0 := by
    rw [map_add, Q, Q, e.exchange (c.L p X) U Y, e.exchange (c.L p Y) U X]
    exact e.skew U X Y
  apply eq_neg_of_add_eq_zero_left
  by_contra hn
  exact (e.eqs.posG _ hn).ne' (h _)

theorem diagonal (X : F) : c.Q p X X = 0 := by
  have h : c.g p (c.Q p X X) (c.Q p X X) = 0 := by
    have hh := congrArg (c.g p (c.Q p X X)) (e.antisymm X X)
    rw [map_neg] at hh
    linarith only [hh]
  by_contra hn
  exact (e.eqs.posG _ hn).ne' h

theorem vertical (X Y Z : F) :
    c.g p (c.L p Z) (c.Q p X Y) = 0 := by
  have h (U V W : F) : c.g p (c.L p W) (c.Q p U V) =
      c.g p (c.L p U) (c.Q p W V) := e.exchange _ _ _
  have k (U V W : F) : c.g p (c.L p W) (c.Q p U V) =
      -c.g p (c.L p W) (c.Q p V U) := by rw [e.antisymm U V, map_neg]
  linarith only [h X Y Z, h Y X Z, h X Z Y, k X Y Z, k X Z Y, k Y Z X]

theorem split_B (X Y : F) :
    c.B p X Y = c.Q p X Y + c.L p (c.C (c.P p) X Y) :=
  (eq_sub_iff_add_eq.mp (e.formula X Y)).symm

theorem projected (X Y Z : F) :
    c.g p (c.B p X Y) (c.L p Z) = c.h (c.P p) (c.C (c.P p) X Y) Z := by
  rw [e.split_B, map_add, ContinuousLinearMap.add_apply,
    e.eqs.symG (c.Q p X Y) _, e.vertical, zero_add, e.lift_inner]

theorem BB (X Y Z W : F) :
    c.g p (c.B p X Y) (c.B p Z W) =
      c.g p (c.Q p X Y) (c.Q p Z W) +
      c.h (c.P p) (c.C (c.P p) X Y) (c.C (c.P p) Z W) := by
  rw [e.split_B Z W, map_add, e.projected, e.split_B X Y,
    map_add, ContinuousLinearMap.add_apply, e.vertical, add_zero]

theorem posH (X : F) (hx : X ≠ 0) : 0 < c.h (c.P p) X X := by
  rw [← e.lift_inner]
  apply e.eqs.posG
  intro h
  exact hx (by rw [← e.eqs.proj X,h,map_zero])

theorem kernel (X Y : F) : fderiv ℝ c.P p (c.Q p X Y) = 0 := by
  by_contra hn
  have h := e.posH _ hn
  rw [← e.eqs.dual, e.eqs.symG, e.vertical] at h
  exact lt_irrefl _ h

theorem bracket (X Y : F) :
    fderiv ℝ c.L p (c.L p X) Y - fderiv ℝ c.L p (c.L p Y) X =
    c.Q p X Y - c.Q p Y X := by
  rw [e.formula X Y, e.formula Y X, e.eqs.symC X Y]
  simp only [B,N,e.eqs.symD (c.L p X) (c.L p Y)]
  abel

/-- Vertical correction when differentiating a basic field along the
vertical part of a bracket. -/
theorem mixed (X Y Z W : F) :
    c.g p (c.N p (c.Q p X Y) Z) (c.L p W) =
    c.g p (c.Q p X Y) (c.Q p W Z) := by
  have hc : c.A p (c.Q p X Y) Z = c.N p (c.Q p X Y) Z := by
    simp [A,e.kernel]
  rw [← hc, e.eqs.symG, e.exchange]
  rfl

end Compatible

structure Regular (c : Charts E F) (p : E) : Prop where
  basic : c.Compatible p
  L2 : ContDiffAt ℝ 2 c.L p
  dC : DifferentiableAt ℝ c.C (c.P p)
  dD : DifferentiableAt ℝ c.D p

def iter (c : Charts E F) (p : E) (X Y Z : F) :=
  fderiv ℝ (fun q => c.B q Y Z) p (c.L p X) + c.D p (c.L p X) (c.B p Y Z)

namespace Regular
variable (e : c.Regular p)
include e

theorem dB (Y Z : F) : DifferentiableAt ℝ (fun q => c.B q Y Z) p := by
  have hl := e.L2.differentiableAt one_le_two
  have hl' := (e.L2.fderiv_right (m := 1) le_rfl).differentiableAt le_rfl
  have hy := hl.clm_apply (differentiableAt_const Y)
  have hz := hl.clm_apply (differentiableAt_const Z)
  exact ((hl'.clm_apply hy).clm_apply (differentiableAt_const Z)).add
    ((e.dD.clm_apply hy).clm_apply hz)

theorem B_deriv (U : E) (Y Z : F) :
    fderiv ℝ (fun q => c.B q Y Z) p U =
      c.N p (fderiv ℝ c.L p U Y) Z +
      fderiv ℝ (fderiv ℝ c.L) p U (c.L p Y) Z +
      fderiv ℝ c.D p U (c.L p Y) (c.L p Z) +
      c.D p (c.L p Y) (fderiv ℝ c.L p U Z) := by
  have hl := (e.L2.differentiableAt one_le_two).hasFDerivAt
  have hl' := ((e.L2.fderiv_right (m := 1) le_rfl).differentiableAt le_rfl).hasFDerivAt
  have hy := hl.clm_apply (hasFDerivAt_const Y p (𝕜 := ℝ))
  have hz := hl.clm_apply (hasFDerivAt_const Z p (𝕜 := ℝ))
  have hd := DifferentiableAt.hasFDerivAt (f := c.D) (𝕜 := ℝ) e.dD
  have hb := ((hl'.clm_apply hy).clm_apply (hasFDerivAt_const Z p (𝕜 := ℝ))).fun_add
    ((hd.clm_apply hy).clm_apply hz)
  unfold B N
  rw [hb.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.zero_apply, map_zero, zero_add]
  abel

/- The paired iterated derivative is obtained by differentiating the
identity for the horizontal component of B along an actual lift. -/
set_option maxHeartbeats 500000 in
theorem iter_pair (X Y Z W : F) :
    c.g p (c.iter p X Y Z) (c.L p W) =
      c.h (c.P p) (fderiv ℝ c.C (c.P p) X Y Z +
        c.C (c.P p) X (c.C (c.P p) Y Z)) W -
      c.g p (c.Q p Y Z) (c.Q p X W) := by
  have h := e.basic.eqs
  have hp := (h.P2.differentiableAt one_le_two).hasFDerivAt
  have hc := DifferentiableAt.hasFDerivAt (f := c.C) (𝕜 := ℝ) e.dC
  have hh := DifferentiableAt.hasFDerivAt (f := c.h) (𝕜 := ℝ) h.h1
  have hg := DifferentiableAt.hasFDerivAt (f := c.g) (𝕜 := ℝ) h.g1
  have hl := (e.L2.differentiableAt one_le_two).hasFDerivAt
  have hy := hasFDerivAt_const Y p (𝕜 := ℝ)
  have hz := hasFDerivAt_const Z p (𝕜 := ℝ)
  have hw := hasFDerivAt_const W p (𝕜 := ℝ)
  have hg' := (hg.clm_apply (e.dB Y Z).hasFDerivAt).clm_apply (hl.clm_apply hw)
  have hh' := ((hh.comp p hp).clm_apply (((hc.comp p hp).clm_apply hy).clm_apply hz)).clm_apply hw
  have he : (fun q => c.g q (c.B q Y Z) (c.L q W)) =ᶠ[𝓝 p]
      (fun q => c.h (c.P q) (c.C (c.P q) Y Z) W) := by
    filter_upwards [eventually_eventually_nhds.mpr e.basic] with q hq
    exact Compatible.projected hq Y Z W
  have hd := congrArg (fun T : E →L[ℝ] ℝ => T (c.L p X)) he.fderiv_eq
  simp only [Function.comp_apply] at hh'
  rw [hg'.fderiv, hh'.fderiv] at hd
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.zero_apply, map_zero,
    zero_add, h.metG, h.metH, h.proj] at hd
  have hb := e.basic.BB Y Z X W
  change c.g p (c.B p Y Z) (fderiv ℝ c.L p (c.L p X) W +
    c.D p (c.L p X) (c.L p W)) = _ at hb
  rw [map_add] at hb
  simp only [iter, map_add, ContinuousLinearMap.add_apply]
  linarith only [hd,hb]

theorem iter_swap (X Y Z : F) :
    c.iter p X Y Z - c.iter p Y X Z =
      curvature c.D p (c.L p X) (c.L p Y) (c.L p Z) +
      c.N p (c.Q p X Y) Z - c.N p (c.Q p Y X) Z := by
  have h := (e.L2.isSymmSndFDerivAt (by simp)).eq (c.L p X) (c.L p Y)
  have he : c.N p (c.Q p X Y) Z - c.N p (c.Q p Y X) Z =
      c.N p (fderiv ℝ c.L p (c.L p X) Y) Z - c.N p (fderiv ℝ c.L p (c.L p Y) X) Z := by
    have hs (U V : E) : c.N p (U-V) Z = c.N p U Z - c.N p V Z := by
      simp only [N,map_sub,ContinuousLinearMap.sub_apply]
      abel
    rw [← hs, ← hs, e.basic.bracket]
  rw [add_sub_assoc, he, iter, iter, e.B_deriv, e.B_deriv,h]
  simp only [curvature,B,N,map_add]
  abel

/-- The full four-vector identity. -/
theorem horizontal (X Y Z W : F) :
    c.h (c.P p) (curvature c.C (c.P p) X Y Z) W =
      c.g p (curvature c.D p (c.L p X) (c.L p Y) (c.L p Z)) (c.L p W) +
      c.g p (c.Q p Y Z) (c.Q p X W) -
      c.g p (c.Q p X Z) (c.Q p Y W) +
      c.g p (c.Q p X Y) (c.Q p W Z) -
      c.g p (c.Q p Y X) (c.Q p W Z) := by
  have hs := congrArg (fun R : E => c.g p R (c.L p W)) (e.iter_swap X Y Z)
  simp only [map_sub,map_add,ContinuousLinearMap.sub_apply,ContinuousLinearMap.add_apply,
    e.iter_pair,e.basic.mixed] at hs
  simp only [curvature,map_sub,ContinuousLinearMap.sub_apply,map_add,ContinuousLinearMap.add_apply] at hs ⊢
  linarith only [hs]

/-- Horizontal O'Neill equality. Q is half the vertical bracket by
Compatible.antisymm and Compatible.bracket. -/
theorem numerator (X Y : F) :
    c.h (c.P p) (curvature c.C (c.P p) X Y Y) X =
      c.g p (curvature c.D p (c.L p X) (c.L p Y) (c.L p Y)) (c.L p X) +
      3 * c.g p (c.Q p X Y) (c.Q p X Y) := by
  rw [e.horizontal, e.basic.diagonal, e.basic.diagonal, e.basic.antisymm Y X]
  simp only [map_zero, map_neg, ContinuousLinearMap.neg_apply]
  ring

theorem comparison (X Y : F) :
    c.g p (curvature c.D p (c.L p X) (c.L p Y) (c.L p Y)) (c.L p X) ≤
      c.h (c.P p) (curvature c.C (c.P p) X Y Y) X := by
  rw [e.numerator]
  by_cases hn : c.Q p X Y = 0
  · rw [hn,map_zero,mul_zero,add_zero]
  · linarith only [e.basic.eqs.posG _ hn]

end Regular
end Charts
#print axioms Charts.Regular.horizontal
#print axioms Charts.Regular.numerator
#print axioms Charts.Regular.comparison
end Diameter.QuotCheck
