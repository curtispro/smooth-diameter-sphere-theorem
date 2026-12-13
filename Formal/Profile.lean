import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The cap profile and the logarithmic parameter (Section 4)

The two curvature functions below are defined by their continuous formulas even
at the center. Their expressions in terms of derivatives of the profile require
a nonzero radius. The final estimates use the product-coordinate Riccati formula.
-/
noncomputable section
open Filter Topology
open scoped ContDiff

namespace CapProfile

def f (t : ℝ) : ℝ := t / (1 + t ^ 2) ^ (1 / 4 : ℝ)

def slope (t : ℝ) : ℝ := (1 + t ^ 2 / 2) / (1 + t ^ 2) ^ (5 / 4 : ℝ)

def radial (t : ℝ) : ℝ := (6 + t ^ 2) / (4 * (1 + t ^ 2) ^ 2)

def tangential (t : ℝ) : ℝ :=
  1 / (Real.sqrt (1 + t ^ 2) + 1) + (1 + 3 * t ^ 2 / 4) / (1 + t ^ 2) ^ 2

def clock (α t₀ t : ℝ) : ℝ := α * Real.log (t / t₀)

def finish (α t₀ : ℝ) : ℝ := t₀ * Real.exp (1 / α)

variable {t α t₀ : ℝ}

private lemma base_pos (t : ℝ) : 0 < 1 + t ^ 2 := by positivity

private lemma fifth (t : ℝ) :
    (1 + t ^ 2) ^ (5 / 4 : ℝ) = (1 + t ^ 2) ^ (1 / 4 : ℝ) * (1 + t ^ 2) := by
  rw [show (5 / 4 : ℝ) = 1 / 4 + 1 by norm_num, Real.rpow_add_one (base_pos t).ne']

private lemma quarter_sq (t : ℝ) :
    ((1 + t ^ 2) ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt (1 + t ^ 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (base_pos t).le]
  norm_num

/-- Smoothness holds on the whole real line, including the center. -/
theorem smooth_f : ContDiff ℝ ∞ f := by
  unfold f
  exact contDiff_id.div
    ((contDiff_const.add (contDiff_id.pow 2)).rpow_const_of_ne
      (fun x => (base_pos x).ne')) (fun x => (Real.rpow_pos_of_pos (base_pos x) _).ne')

theorem f_odd (t : ℝ) : f (-t) = -f t := by simp [f, neg_div]

@[simp] theorem f_zero : f 0 = 0 := by simp [f]

@[simp] theorem slope_zero : slope 0 = 1 := by simp [slope]

theorem f_pos (ht : 0 < t) : 0 < f t := by unfold f; positivity

theorem slope_pos (t : ℝ) : 0 < slope t := by unfold slope; positivity

theorem slope_lt_one_of_ne (ht : t ≠ 0) : slope t < 1 := by
  have hp := sq_pos_of_ne_zero ht
  apply (div_lt_one (Real.rpow_pos_of_pos (base_pos t) (5 / 4 : ℝ))).2
  calc
    1 + t ^ 2 / 2 < 1 + t ^ 2 := by linarith
    _ ≤ (1 + t ^ 2) ^ (5 / 4 : ℝ) :=
      Real.self_le_rpow_of_one_le (by linarith) (by norm_num)

theorem slope_lt_one (ht : 0 < t) : slope t < 1 := slope_lt_one_of_ne ht.ne'

private lemma hasDerivAt_base (t : ℝ) :
    HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * t) t := by
  exact (((hasDerivAt_id' t).pow 2).const_add 1).congr_deriv (by norm_num)

theorem hasDerivAt_f (t : ℝ) : HasDerivAt f (slope t) t := by
  have hq := (hasDerivAt_base t).rpow_const (p := 1 / 4) (.inl (base_pos t).ne')
  refine ((hasDerivAt_id' t).fun_div hq (Real.rpow_pos_of_pos (base_pos t) _).ne').congr_deriv ?_
  dsimp [slope]
  rw [Real.rpow_sub_one (base_pos t).ne', fifth]
  field_simp
  ring

theorem hasDerivAt_slope (t : ℝ) : HasDerivAt slope (-radial t * f t) t := by
  have hn : HasDerivAt (fun x : ℝ => 1 + x ^ 2 / 2) t t := by
    refine ((((hasDerivAt_id' t).pow 2).div_const 2).const_add 1).congr_deriv ?_
    norm_num
  have hq := (hasDerivAt_base t).rpow_const (p := 5 / 4) (.inl (base_pos t).ne')
  refine (hn.fun_div hq (Real.rpow_pos_of_pos (base_pos t) _).ne').congr_deriv ?_
  dsimp [f, radial]
  rw [show (5 / 4 : ℝ) - 1 = 1 / 4 by norm_num, fifth]
  field_simp
  ring

theorem deriv_f : deriv f = slope := funext fun t => (hasDerivAt_f t).deriv

theorem radial_formula (ht : 0 < t) : -deriv (deriv f) t / f t = radial t := by
  rw [deriv_f, (hasDerivAt_slope t).deriv, neg_mul, neg_neg,
    mul_div_cancel_right₀ _ (f_pos ht).ne']

theorem radial_pos (t : ℝ) : 0 < radial t := by unfold radial; positivity

theorem tangential_pos (t : ℝ) : 0 < tangential t := by unfold tangential; positivity

theorem tangential_formula (ht : 0 < t) :
    (1 - (deriv f t) ^ 2) / (f t) ^ 2 = tangential t := by
  have hs : 1 / (Real.sqrt (1 + t ^ 2) + 1) = (Real.sqrt (1 + t ^ 2) - 1) / t ^ 2 := by
    field_simp
    nlinarith [Real.sq_sqrt (base_pos t).le]
  rw [deriv_f]
  unfold tangential slope f
  rw [hs, fifth, div_pow, div_pow, mul_pow, quarter_sq]
  field_simp
  ring

@[simp] theorem radial_zero : radial 0 = 3 / 2 := by norm_num [radial]

@[simp] theorem tangential_zero : tangential 0 = 3 / 2 := by norm_num [tangential]

theorem center_limits :
    Tendsto (fun t => -deriv (deriv f) t / f t) (𝓝[>] (0 : ℝ)) (𝓝 (3 / 2)) ∧
    Tendsto (fun t => (1 - (deriv f t) ^ 2) / (f t) ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 (3 / 2)) := by
  have hr : Continuous radial := by unfold radial; fun_prop (disch := intros; positivity)
  have hk : Continuous tangential := by unfold tangential; fun_prop (disch := intros; positivity)
  constructor
  · have h := (hr.continuousAt (x := 0)).continuousWithinAt (s := Set.Ioi 0)
    rw [← radial_zero]
    exact h.tendsto.congr' (eventually_mem_nhdsWithin.mono fun _ ht => (radial_formula ht).symm)
  · have h := (hk.continuousAt (x := 0)).continuousWithinAt (s := Set.Ioi 0)
    rw [← tangential_zero]
    exact h.tendsto.congr' (eventually_mem_nhdsWithin.mono fun _ ht => (tangential_formula ht).symm)

theorem f_sq_div_sq (ht : 0 < t) :
    f t ^ 2 / t ^ 2 = 1 / Real.sqrt (1 + t ^ 2) := by
  rw [f, div_pow, quarter_sq]
  field_simp

/-- This gives a concrete choice of the large starting radius for the Gauss bound. -/
theorem f_sq_div_sq_bound (ht : 0 < t) : f t ^ 2 / t ^ 2 ≤ 1 / t := by
  rw [f_sq_div_sq ht]
  apply one_div_le_one_div_of_le ht
  nlinarith [Real.sq_sqrt (base_pos t).le, Real.sqrt_nonneg (1 + t ^ 2)]

theorem radial_lower (ht : 1 ≤ t) : 1 / (4 * t ^ 2) ≤ radial t := by
  have h : 0 < t := by linarith
  unfold radial
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (t - 1)]

theorem ratio (ht : 0 < t) : t * (slope t / f t) = (1 + t ^ 2 / 2) / (1 + t ^ 2) := by
  unfold slope f
  rw [fifth]
  field_simp

theorem ratio_le_one (ht : 0 < t) : t * (slope t / f t) ≤ 1 := by
  rw [ratio ht, div_le_one (base_pos t)]
  linarith [sq_nonneg t]

theorem riccati_factor (ht : 0 < t) :
    1 - 2 * t * (slope t / f t) = -1 / (1 + t ^ 2) := by
  rw [mul_assoc, ratio ht]
  field_simp
  ring

theorem riccati_factor_bound (ht : 0 < t) : |1 - 2 * t * (slope t / f t)| ≤ 1 := by
  rw [riccati_factor ht, abs_div, abs_neg, abs_one, abs_of_pos (base_pos t),
    div_le_one (base_pos t)]
  linarith [sq_nonneg t]

theorem hasDerivAt_clock (α : ℝ) (ht₀ : 0 < t₀) (ht : 0 < t) :
    HasDerivAt (clock α t₀) (α / t) t := by
  refine ((((hasDerivAt_id' t).div_const t₀).log (div_pos ht ht₀).ne').const_mul α).congr_deriv ?_
  dsimp
  field_simp

theorem clock_start (α : ℝ) (ht₀ : 0 < t₀) : clock α t₀ t₀ = 0 := by
  simp [clock, div_self ht₀.ne']

theorem clock_finish (hα : 0 < α) (ht₀ : 0 < t₀) : clock α t₀ (finish α t₀) = 1 := by
  unfold clock finish
  rw [mul_div_cancel_left₀ _ ht₀.ne', Real.log_exp]
  field_simp

theorem finish_gt_start (hα : 0 < α) (ht₀ : 0 < t₀) : t₀ < finish α t₀ := by
  exact lt_mul_of_one_lt_right ht₀ (Real.one_lt_exp_iff.mpr (by positivity))

theorem clock_nonpos (hα : 0 < α) (ht₀ : 0 < t₀) (ht : 0 < t) (hle : t ≤ t₀) :
    clock α t₀ t ≤ 0 :=
  mul_nonpos_of_nonneg_of_nonpos hα.le
    (Real.log_nonpos (div_pos ht ht₀).le ((div_le_one ht₀).2 hle))

/-- The scalar derivative needed in the change of the shape operator. -/
theorem hasDerivAt_ratio (ht : 0 < t) :
    HasDerivAt (fun x => slope x / f x) (-radial t - (slope t / f t) ^ 2) t := by
  have hf := (f_pos ht).ne'
  refine ((hasDerivAt_slope t).fun_div (hasDerivAt_f t) hf).congr_deriv ?_
  field_simp

theorem hasDerivAt_speed (α : ℝ) (ht : 0 < t) :
    HasDerivAt (fun x => α / x) (-(α / t ^ 2)) t := by
  refine ((hasDerivAt_const t α).fun_div (hasDerivAt_id' t) ht.ne').congr_deriv ?_
  simp [neg_div]

section Shape

/- The product coordinates identify successive slice tangent spaces. We use
a fixed real normed algebra to take the derivative in these coordinates. -/
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

def shape (α t₀ : ℝ) (B : ℝ → A) (t : ℝ) : A :=
  (slope t / f t) • (1 : A) + (α / t) • B (clock α t₀ t)

def riccati (α t₀ : ℝ) (B : ℝ → A) (t : ℝ) : A :=
  -deriv (shape α t₀ B) t - (shape α t₀ B t) ^ 2

theorem riccati_formula (ht₀ : 0 < t₀) (ht : 0 < t) {B : ℝ → A} {D : A}
    (hB : HasDerivAt B D (clock α t₀ t)) :
    riccati α t₀ B t = radial t • (1 : A)
      + (α / t ^ 2 * (1 - 2 * t * (slope t / f t))) • B (clock α t₀ t)
      - (α ^ 2 / t ^ 2) • (D + B (clock α t₀ t) ^ 2) := by
  have hcomp := hB.scomp t (hasDerivAt_clock α ht₀ ht)
  have hd := ((hasDerivAt_ratio ht).smul_const (1 : A)).fun_add
    ((hasDerivAt_speed α ht).fun_smul hcomp)
  have hc : α / t ^ 2 * (1 - 2 * t * (slope t / f t)) =
      α / t ^ 2 - 2 * (α / t) * (slope t / f t) := by field_simp
  dsimp only [Function.comp_apply] at hd
  unfold riccati shape
  rw [hd.deriv, hc, ← div_pow]
  simp only [pow_two, add_mul, mul_add, smul_mul_assoc,
    mul_smul_comm, one_mul, mul_one, smul_smul]
  module

variable {K : ℝ}

/-- The same smallness condition below controls both the shape and its
Riccati expression when the bound K is uniform along a path. -/
def small (α K : ℝ) : Prop := α * K + α ^ 2 * (K + K ^ 2) ≤ 1 / 8

theorem eventually_small (K : ℝ) : ∀ᶠ a in 𝓝[>] (0 : ℝ), small a K := by
  have h : Continuous (fun a : ℝ => a * K + a ^ 2 * (K + K ^ 2)) := by fun_prop
  have h₀ := (h.continuousAt (x := 0)).continuousWithinAt (s := Set.Ioi 0)
  exact (h₀.tendsto.eventually (gt_mem_nhds (b := (1 / 8 : ℝ)) (by norm_num))).mono
    (fun _ ha => le_of_lt ha)

theorem shape_bound [NormOneClass A] (hα : 0 ≤ α) (ht : 0 < t) {B : ℝ → A}
    (hB : ‖B (clock α t₀ t)‖ ≤ K) (hs : small α K) :
    ‖shape α t₀ B t‖ ≤ 2 / t := by
  have hk := (norm_nonneg _).trans hB
  have hsmall : α * K ≤ 1 := by
    unfold small at hs
    linarith [show 0 ≤ α ^ 2 * (K + K ^ 2) by positivity]
  have hr : slope t / f t ≤ 1 / t := by
    rw [le_div_iff₀ ht, mul_comm]
    exact ratio_le_one ht
  unfold shape
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_one, mul_one, Real.norm_eq_abs,
    abs_of_pos (div_pos (slope_pos t) (f_pos ht)), Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg hα ht.le)]
  have hb : α / t * ‖B (clock α t₀ t)‖ ≤ 1 / t := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left hB hα).trans hsmall) ht.le
  calc
    _ ≤ 1 / t + 1 / t := add_le_add hr hb
    _ = 2 / t := by ring

theorem riccati_error (hα : 0 ≤ α) (ht₀ : 0 < t₀) (ht : 0 < t) {B : ℝ → A} {D : A}
    (hd : HasDerivAt B D (clock α t₀ t))
    (hB : ‖B (clock α t₀ t)‖ ≤ K) (hD : ‖D‖ ≤ K) (hs : small α K) :
    ‖riccati α t₀ B t - radial t • (1 : A)‖ ≤ 1 / (8 * t ^ 2) := by
  have hk := (norm_nonneg _).trans hB
  have hsum : ‖D + B (clock α t₀ t) ^ 2‖ ≤ K + K ^ 2 := by
    rw [sq, sq K]
    exact (norm_add_le _ _).trans
      (add_le_add hD ((norm_mul_le _ _).trans (mul_le_mul hB hB (norm_nonneg _) hk)))
  rw [riccati_formula ht₀ ht hd, sub_right_comm, add_sub_cancel_left]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (div_nonneg hα (sq_nonneg t)), Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (sq_nonneg α) (sq_nonneg t))]
  have hcoef : α / t ^ 2 * |1 - 2 * t * (slope t / f t)| ≤ α / t ^ 2 :=
    mul_le_of_le_one_right (by positivity) (riccati_factor_bound ht)
  calc
    _ ≤ α / t ^ 2 * K + α ^ 2 / t ^ 2 * (K + K ^ 2) :=
      add_le_add (mul_le_mul hcoef hB (norm_nonneg _) (by positivity))
        (mul_le_mul_of_nonneg_left hsum (by positivity))
    _ = (α * K + α ^ 2 * (K + K ^ 2)) / t ^ 2 := by ring
    _ ≤ (1 / 8) / t ^ 2 := div_le_div_of_nonneg_right hs (sq_nonneg t)
    _ = 1 / (8 * t ^ 2) := by ring

end Shape

open scoped RealInnerProductSpace

/-- At a fixed radius, choose the norm induced by that slice's metric in the
product coordinates. No commutativity of endomorphisms is required. -/
theorem riccati_lower {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℝ} (hα : 0 ≤ α) (ht₀ : 0 < t₀) (ht : 1 ≤ t)
    {B : ℝ → E →L[ℝ] E} {D : E →L[ℝ] E}
    (hd : HasDerivAt B D (clock α t₀ t)) (hB : ‖B (clock α t₀ t)‖ ≤ K) (hD : ‖D‖ ≤ K)
    (hs : small α K) {X : E} (hX : ‖X‖ = 1) :
    1 / (8 * t ^ 2) ≤ ⟪riccati α t₀ B t X, X⟫ := by
  have he := riccati_error hα ht₀ (by linarith : 0 < t) hd hB hD hs
  let e : E →L[ℝ] E := riccati α t₀ B t - radial t • (1 : E →L[ℝ] E)
  have h1 : |⟪e X, X⟫| ≤ 1 / (8 * t ^ 2) := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [hX, mul_one]
    exact (e.le_opNorm X).trans (by rw [hX, mul_one]; exact he)
  dsimp only [e] at h1
  rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply, inner_sub_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, hX, one_pow, mul_one] at h1
  have h2 : 1 / (4 * t ^ 2) = 2 * (1 / (8 * t ^ 2)) := by ring
  linarith [(abs_le.mp h1).1, radial_lower ht]

section Codazzi

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The right side of the Codazzi identity in slice units. Here E has the
inner product of h, L is the covariant derivative of B with respect to h,
and X,Y are measured in h. Each input to the slice tensor is divided by f,
while contracting with the slice metric contributes a factor of f². -/
def codazzi (α t : ℝ) (L : E →L[ℝ] E →L[ℝ] E) (X Y : E) : ℝ :=
  let x := (f t)⁻¹ • X
  let y := (f t)⁻¹ • Y
  (f t) ^ 2 * ⟪(α / t) • (L x y - L y x), x⟫

theorem codazzi_scale (α : ℝ) (ht : 0 < t) (L : E →L[ℝ] E →L[ℝ] E) (X Y : E) :
    codazzi α t L X Y = α / (t * f t) * (⟪L X Y, X⟫ - ⟪L Y X, X⟫) := by
  have hf := (f_pos ht).ne'
  simp only [codazzi, map_smul, ContinuousLinearMap.smul_apply, inner_sub_left,
    real_inner_smul_left, real_inner_smul_right]
  field_simp

private lemma tensor_bound {L : E →L[ℝ] E →L[ℝ] E} {K : ℝ} (hL : ‖L‖ ≤ K)
    {X Y Z : E} (hX : ‖X‖ = 1) (hY : ‖Y‖ = 1) (hZ : ‖Z‖ = 1) :
    |⟪L X Y, Z⟫| ≤ K := by
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [hZ, mul_one]
  refine ((L X).le_opNorm Y).trans ?_
  rw [hY, mul_one]
  exact (L.le_opNorm X).trans (by rw [hX, mul_one]; exact hL)

theorem codazzi_bound (hα : 0 ≤ α) (ht : 0 < t)
    {L : E →L[ℝ] E →L[ℝ] E} {K : ℝ} (hL : ‖L‖ ≤ K)
    {X Y : E} (hX : ‖X‖ = 1) (hY : ‖Y‖ = 1) :
    |codazzi α t L X Y| ≤ 2 * K * α / (t * f t) := by
  have hc := div_nonneg hα (mul_pos ht (f_pos ht)).le
  have hb : |⟪L X Y, X⟫ - ⟪L Y X, X⟫| ≤ 2 * K := by
    rw [two_mul]
    exact (abs_sub _ _).trans (add_le_add (tensor_bound hL hX hY hX)
      (tensor_bound hL hY hX hX))
  rw [codazzi_scale α ht, abs_mul, abs_of_nonneg hc]
  exact (mul_le_mul_of_nonneg_left hb hc).trans_eq (by ring)

end Codazzi

end CapProfile

#print axioms CapProfile.smooth_f
#print axioms CapProfile.hasDerivAt_f
#print axioms CapProfile.hasDerivAt_slope
#print axioms CapProfile.center_limits
#print axioms CapProfile.hasDerivAt_clock
#print axioms CapProfile.riccati_formula
#print axioms CapProfile.shape_bound
#print axioms CapProfile.riccati_lower
#print axioms CapProfile.codazzi_bound
#print axioms CapProfile.eventually_small
