import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The seam and return deformation of Section 3

The scalar comparisons are stated in the same normalization as the horizontal
plane estimate. The cometric part works in a finite-dimensional real inner
product space after identifying covectors with vectors by a reference metric.
-/

noncomputable section
namespace Diameter.Return

open Filter Real
open scoped Topology ContDiff RealInnerProductSpace

variable {F r d p v τ b s L : ℝ}

def Angular (F r d p : ℝ) : Prop :=
  8 * F * max (p * d) 0 / r ^ 3 < (1 - p ^ 2) / F ^ 2

/-- The negative slopes only require the strict lower bound -1. -/
theorem angular_interval (hF : 0 < F) (hr : 0 < r) (hd : 0 ≤ d)
    (hn : Angular F r d p) (hv : -1 < v) (hvp : v ≤ p) : Angular F r d v := by
  unfold Angular at *
  rcases le_total v 0 with h | h
  · rw [max_eq_right (mul_nonpos_of_nonpos_of_nonneg h hd), mul_zero, zero_div]
    exact div_pos (by nlinarith) (by positivity)
  · calc
      _ ≤ 8 * F * max (p * d) 0 / r ^ 3 := by gcongr
      _ < (1 - p ^ 2) / F ^ 2 := hn
      _ ≤ _ := div_le_div_of_nonneg_right
        (sub_le_sub_left (pow_le_pow_left₀ h hvp 2) 1) (sq_nonneg _)

/-- One neighborhood works for all the slopes in the enlarged seam interval.
This controls simultaneous errors in the value F, the radius r and its slope d.
The hypotheses use the strictly positive common seam derivative. -/
theorem seam_neighborhood (hF : 0 < F) (hr : 0 < r) (hd : 0 < d)
    (hd' : d < 1) (hn : Angular F r d p) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ F' r' d' v : ℝ,
      |F' - F| < ε → |r' - r| < ε → |d' - d| < ε →
      -(1 / 2) - ε ≤ v → v ≤ p + ε →
      0 < F' ∧ 0 < r' ∧ |d'| < 1 ∧ Angular F' r' d' v := by
  let x : ℝ × ℝ × ℝ × ℝ := (F, r, d, p)
  let f : ℝ × ℝ × ℝ × ℝ → ℝ :=
    fun w => 8 * w.1 * max (w.2.2.2 * w.2.2.1) 0 / w.2.1 ^ 3
  let g : ℝ × ℝ × ℝ × ℝ → ℝ := fun w => (1 - w.2.2.2 ^ 2) / w.1 ^ 2
  have hf : ContinuousAt f x := by
    unfold f
    fun_prop (disch := dsimp [x]; positivity)
  have hg : ContinuousAt g x := by
    unfold g
    fun_prop (disch := dsimp [x]; positivity)
  have h : ∀ᶠ y in 𝓝 x, f y < g y :=
    hf.eventually_lt hg (show f x < g x from hn)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp h
  let ε := min (δ / 2) (min (1 / 4) (min F (min r (min d (1 - d)))))
  have hε : 0 < ε := by
    have hu : 0 < 1 - d := by linarith
    unfold ε
    positivity
  have hb : ε ≤ δ / 2 ∧ ε ≤ 1 / 4 ∧ ε ≤ F ∧ ε ≤ r ∧ ε ≤ d ∧ ε ≤ 1 - d := by
    simp only [← le_min_iff]
    exact le_rfl
  obtain ⟨he₀, he₁, he₂, he₃, he₄, he₅⟩ := hb
  have he : ε < δ := by linarith
  refine ⟨ε, hε, ?_⟩
  intro F' r' d' v h₁ h₂ h₃ hl hu
  have hF' : 0 < F' := by linarith [(abs_lt.mp h₁).1]
  have hr' : 0 < r' := by linarith [(abs_lt.mp h₂).1]
  have hd₀ : 0 < d' := by linarith [(abs_lt.mp h₃).1]
  have hd₁ : d' < 1 := by linarith [(abs_lt.mp h₃).2]
  have hy : (F', r', d', p + ε) ∈ Metric.ball x δ := by
    simp only [Metric.mem_ball, x, Prod.dist_eq, Real.dist_eq, max_lt_iff,
      add_sub_cancel_left, abs_of_pos hε]
    exact ⟨h₁.trans he, h₂.trans he, h₃.trans he, he⟩
  exact ⟨hF', hr', by rwa [abs_of_pos hd₀],
    angular_interval hF' hr' hd₀.le (hball hy) (by linarith) hu⟩

def blend (τ a b : ℝ) := (1 - τ) * a + τ * b

def path (τ : ℝ) (f g : ℝ → ℝ) := fun x => blend τ (f x) (g x)

theorem blend_le_max {a : ℝ} (ht : 0 ≤ τ) (ht' : τ ≤ 1) (ha : a ≤ b) :
    a ≤ blend τ a b ∧ blend τ a b ≤ b := by
  unfold blend
  constructor
  · nlinarith
  · nlinarith

theorem blend_strict {a c : ℝ} (ht : 0 ≤ τ) (ht' : τ ≤ 1) (ha : a < c) (hb : b < c) :
    blend τ a b < c := by
  unfold blend
  rcases lt_or_eq_of_le ht' with h | h
  · linarith [mul_lt_mul_of_pos_left ha (sub_pos.mpr h),
      mul_le_mul_of_nonneg_left hb.le ht]
  · simp [h, hb]

theorem path_smooth {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun q : ℝ × ℝ => path q.1 f g q.2) := by
  unfold path blend
  fun_prop

private theorem path_first {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (τ : ℝ) : deriv (path τ f g) = path τ (deriv f) (deriv g) := by
  funext x
  have hf' := ((contDiff_infty_iff_deriv.mp hf).1 x).hasDerivAt
  have hg' := ((contDiff_infty_iff_deriv.mp hg).1 x).hasDerivAt
  exact ((hf'.const_mul (1 - τ)).fun_add (hg'.const_mul τ)).deriv

theorem path_derivatives {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (τ : ℝ) :
    deriv (path τ f g) = path τ (deriv f) (deriv g) ∧
    deriv (deriv (path τ f g)) = path τ (deriv (deriv f)) (deriv (deriv g)) ∧
    deriv (deriv (deriv (path τ f g))) =
      path τ (deriv (deriv (deriv f))) (deriv (deriv (deriv g))) := by
  have h₁ := path_first hf hg τ
  have hf' := (contDiff_infty_iff_deriv.mp hf).2
  have hg' := (contDiff_infty_iff_deriv.mp hg).2
  have h₂ := path_first hf' hg' τ
  have h₃ := path_first (contDiff_infty_iff_deriv.mp hf').2
    (contDiff_infty_iff_deriv.mp hg').2 τ
  exact ⟨h₁, by rw [h₁, h₂], by rw [h₁, h₂, h₃]⟩

private theorem loss_mono {x c : ℝ} (ht : 0 ≤ τ) (ht' : τ ≤ 1)
    (hr : 0 < r) (hb : r ≤ b) (hc : 0 ≤ c) :
    c * max ((1 - τ) * x) 0 / blend τ r b ^ 3 ≤ c * max x 0 / r ^ 3 := by
  have he : (1 - τ) * x ≤ max x 0 := by
    exact (mul_le_mul_of_nonneg_left (le_max_left x 0) (sub_nonneg.mpr ht')).trans
      (mul_le_of_le_one_left (le_max_right _ _) (by linarith))
  exact div_le_div₀ (mul_nonneg hc (le_max_right _ _))
    (mul_le_mul_of_nonneg_left (max_le he (le_max_right _ _)) hc)
    (by positivity) (pow_le_pow_left₀ hr.le (blend_le_max ht ht' hb).1 3)

/-- The two losses cannot increase on the way to any constant majorant b. -/
theorem flatten_losses {q : ℝ} (ht : 0 ≤ τ) (ht' : τ ≤ 1)
    (hF : 0 < F) (hr : 0 < r) (hb : r ≤ b) (hd : |d| < 1) (p : ℝ) :
    r ≤ blend τ r b ∧
    4 * F ^ 2 * max ((1 - τ) * q) 0 / blend τ r b ^ 3 ≤
      4 * F ^ 2 * max q 0 / r ^ 3 ∧
    8 * F * max (p * ((1 - τ) * d)) 0 / blend τ r b ^ 3 ≤
      8 * F * max (p * d) 0 / r ^ 3 ∧ |(1 - τ) * d| < 1 := by
  refine ⟨(blend_le_max ht ht' hb).1, loss_mono ht ht' hr hb (by positivity), ?_, ?_⟩
  · rw [mul_left_comm p (1 - τ) d]
    exact loss_mono ht ht' hr hb (by positivity)
  · rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr ht')]
    exact (mul_le_of_le_one_left (abs_nonneg d) (by linarith)).trans_lt hd

theorem flatten_profile {u : ℝ → ℝ} {q : ℝ}
    (hu : ContDiff ℝ ∞ u) (ht : 0 ≤ τ) (ht' : τ ≤ 1)
    (hF : 0 < F) (hr : 0 < u s) (hb : u s ≤ b)
    (hrad : 4 * F ^ 2 * max (deriv (deriv u) s) 0 / u s ^ 3 < -q / F)
    (hang : Angular F (u s) (deriv u s) p) (hd : |deriv u s| < 1) :
    let w := path τ u (fun _ => b)
    0 < w s ∧ 4 * F ^ 2 * max (deriv (deriv w) s) 0 / w s ^ 3 < -q / F ∧
    Angular F (w s) (deriv w s) p ∧ |deriv w s| < 1 := by
  obtain ⟨h₁, h₂, _⟩ := path_derivatives hu (contDiff_const (c := b)) τ
  obtain ⟨hw, hr', ha', hd'⟩ := flatten_losses (q := deriv (deriv u) s)
    ht ht' hF hr hb hd p
  dsimp only
  rw [h₂, h₁]
  simp only [path, blend, deriv_const', mul_zero, add_zero]
  exact ⟨hr.trans_le hw, hr'.trans_lt hrad, ha'.trans_lt hang, hd'⟩

/-- A constant majorant can be chosen to be the attained maximum. -/
theorem attained_max {u : ℝ → ℝ} (hu : Continuous u) (hL : 0 < L) :
    ∃ x ∈ Set.Icc 0 L, ∀ y ∈ Set.Icc 0 L, u y ≤ u x :=
  isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hL.le) hu.continuousOn

theorem even_radius {u : ℝ → ℝ} (he : ∀ᶠ x in 𝓝 0, u (-x) = u x) (τ b : ℝ) :
    ∀ᶠ x in 𝓝 0, path τ u (fun _ => b) (-x) = path τ u (fun _ => b) x := by
  filter_upwards [he] with x hx
  simp only [path, hx]

section Cometric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The base cometric plus the three rank-one contributions in a fixed chart.
Here t corresponds to the inverse squared fiber radius. -/
def cometric (B : E →L[ℝ] E) (Z : Fin 3 → E) (t : ℝ) : E →L[ℝ] E :=
  B + t • ∑ j, (innerSL ℝ (Z j)).smulRight (Z j)

@[simp] theorem cometric_zero (B : E →L[ℝ] E) (Z : Fin 3 → E) : cometric B Z 0 = B := by
  simp [cometric]

theorem cometric_quadratic (B : E →L[ℝ] E) (Z : Fin 3 → E) (t : ℝ) (x : E) :
    ⟪cometric B Z t x, x⟫ = ⟪B x, x⟫ + t * ∑ j, ⟪Z j, x⟫ ^ 2 := by
  simp only [cometric, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply,
    inner_add_left, real_inner_smul_left, sum_inner, sq]

theorem cometric_positive {B : E →L[ℝ] E} (hB : ∀ x : E, x ≠ 0 → 0 < ⟪B x, x⟫)
    (Z : Fin 3 → E) {t : ℝ} (ht : 0 ≤ t) (x : E) (hx : x ≠ 0) :
    0 < ⟪cometric B Z t x, x⟫ := by
  rw [cometric_quadratic]
  exact add_pos_of_pos_of_nonneg (hB x hx)
    (mul_nonneg ht (Finset.sum_nonneg fun _ _ => sq_nonneg _))

theorem cometric_invertible [FiniteDimensional ℝ E] {B : E →L[ℝ] E}
    (hB : ∀ x : E, x ≠ 0 → 0 < ⟪B x, x⟫) (Z : Fin 3 → E) {t : ℝ} (ht : 0 ≤ t) :
    (cometric B Z t).IsInvertible := by
  have hi : Function.Injective (cometric B Z t) := by
    intro x y hxy
    by_contra h
    have hc := cometric_positive hB Z ht (x - y) (sub_ne_zero.mpr h)
    rw [map_sub, hxy, sub_self, inner_zero_left] at hc
    exact (lt_irrefl _) hc
  exact ⟨(LinearEquiv.ofInjectiveEndo (cometric B Z t).toLinearMap hi).toContinuousLinearEquiv,
    rfl⟩

/-- In particular, the inverse extends smoothly through t = 0. -/
theorem inverse_smooth [FiniteDimensional ℝ E] {B : E →L[ℝ] E}
    (hB : ∀ x : E, x ≠ 0 → 0 < ⟪B x, x⟫) (Z : Fin 3 → E) {t : ℝ} (ht : 0 ≤ t) :
    ContDiffAt ℝ ∞ (fun u => (cometric B Z u).inverse) t := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hc : ContDiff ℝ ∞ (cometric B Z) := by
    unfold cometric
    exact contDiff_const.add (contDiff_id.smul contDiff_const)
  exact (cometric_invertible hB Z ht).contDiffAt_map_inverse.comp t hc.contDiffAt

/-- Smooth dependence on the chart coordinate and deformation parameter
jointly, with only local smoothness of the input fields at the chosen point. -/
theorem inverse_joint_smooth [FiniteDimensional ℝ E]
    {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] {x : U}
    {B : U → E →L[ℝ] E} {Z : Fin 3 → U → E}
    (hB : ∀ v : E, v ≠ 0 → 0 < ⟪B x v, v⟫)
    (hB' : ContDiffAt ℝ ∞ B x) (hZ : ∀ j, ContDiffAt ℝ ∞ (Z j) x)
    {t : ℝ} (ht : 0 ≤ t) :
    ContDiffAt ℝ ∞ (fun q : ℝ × U =>
      (cometric (B q.2) (fun j => Z j q.2) q.1).inverse) (t, x) := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hc : ContDiffAt ℝ ∞ (fun q : ℝ × U =>
      cometric (B q.2) (fun j => Z j q.2) q.1) (t, x) := by
    unfold cometric
    refine (hB'.comp (t, x) contDiffAt_snd).add (contDiffAt_fst.smul ?_)
    apply ContDiffAt.sum
    intro j _
    have hz : ContDiffAt ℝ ∞ (fun q : ℝ × U => Z j q.2) (t, x) :=
      (hZ j).comp (t, x) contDiffAt_snd
    have hd : ContDiffAt ℝ ∞ (fun q : ℝ × U => innerSL ℝ (Z j q.2)) (t, x) :=
      (innerSL ℝ (E := E)).contDiff.contDiffAt.comp (t, x) hz
    exact hd.smulRight hz
  exact (cometric_invertible hB (fun j => Z j x) ht).contDiffAt_map_inverse.comp (t, x) hc

end Cometric

/-- The strict interior inequalities are precisely the two positive
warped-product curvature inequalities together with a positive radius. -/
def Interior (f : ℝ → ℝ) (s : ℝ) : Prop :=
  0 < f s ∧ deriv (deriv f) s < 0 ∧ |deriv f s| < 1

/-- The coordinate in this predicate is inward distance from either pole. -/
def Pole (f : ℝ → ℝ) : Prop :=
  (∀ᶠ x in 𝓝 0, f (-x) = -f x) ∧ f 0 = 0 ∧ deriv f 0 = 1 ∧
    deriv (deriv (deriv f)) 0 < 0

theorem path_interior {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (ht : 0 ≤ τ) (ht' : τ ≤ 1) (h₁ : Interior f s) (h₂ : Interior g s) :
    Interior (path τ f g) s := by
  obtain ⟨hf₀, hf₂, hf₁⟩ := h₁
  obtain ⟨hg₀, hg₂, hg₁⟩ := h₂
  obtain ⟨df, ddf, _⟩ := path_derivatives hf hg τ
  unfold Interior
  rw [ddf, df]
  refine ⟨?_, blend_strict ht ht' hf₂ hg₂, abs_lt.mpr ⟨?_, ?_⟩⟩
  · have h := blend_strict ht ht' (neg_neg_of_pos hf₀) (neg_neg_of_pos hg₀)
    unfold path blend
    unfold blend at h
    linarith
  · have h := blend_strict ht ht' (neg_lt.mp (abs_lt.mp hf₁).1)
      (neg_lt.mp (abs_lt.mp hg₁).1)
    unfold path blend
    unfold blend at h
    linarith
  · exact blend_strict ht ht' (abs_lt.mp hf₁).2 (abs_lt.mp hg₁).2

theorem path_pole {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (ht : 0 ≤ τ) (ht' : τ ≤ 1) (h₁ : Pole f) (h₂ : Pole g) :
    Pole (path τ f g) := by
  obtain ⟨ho, hf₀, hf₁, hf₃⟩ := h₁
  obtain ⟨ho', hg₀, hg₁, hg₃⟩ := h₂
  obtain ⟨df, _, dddf⟩ := path_derivatives hf hg τ
  refine ⟨?_, by simp [path, blend, hf₀, hg₀], ?_, ?_⟩
  · filter_upwards [ho, ho'] with x hx hx'
    simp only [path, blend, hx, hx']
    ring
  · rw [df]
    simp [path, blend, hf₁, hg₁]
  · rw [dddf]
    exact blend_strict ht ht' hf₃ hg₃

def roundProfile (L x : ℝ) := (L / π) * sin (π / L * x)

theorem round_smooth (L : ℝ) : ContDiff ℝ ∞ (roundProfile L) := by
  unfold roundProfile
  fun_prop

theorem round_derivs (hL : 0 < L) :
    deriv (roundProfile L) = (fun x => cos (π / L * x)) ∧
    deriv (deriv (roundProfile L)) = (fun x => -(π / L) * sin (π / L * x)) ∧
    deriv (deriv (deriv (roundProfile L))) = (fun x => -(π / L) ^ 2 * cos (π / L * x)) := by
  have hd (x : ℝ) : HasDerivAt (fun y => π / L * y) (π / L) x := by
    simpa using (hasDerivAt_id' x).const_mul (π / L)
  have h₁ : deriv (roundProfile L) = (fun x => cos (π / L * x)) := by
    funext x
    apply HasDerivAt.deriv
    refine ((hd x).sin.const_mul (L / π)).congr_deriv ?_
    have hp := pi_pos
    field_simp
  have h₂ : deriv (deriv (roundProfile L)) = (fun x => -(π / L) * sin (π / L * x)) := by
    rw [h₁]
    funext x
    exact ((hd x).cos.congr_deriv (by ring)).deriv
  refine ⟨h₁, h₂, ?_⟩
  rw [h₂]
  funext x
  exact (((hd x).sin.const_mul (-(π / L))).congr_deriv (by ring)).deriv

theorem round_interior (hL : 0 < L) (hs : 0 < s) (hs' : s < L) :
    Interior (roundProfile L) s := by
  have hπ := pi_pos
  have ht : π / L * s < π := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hL]
    exact mul_lt_mul_of_pos_left hs' hπ
  have h := sin_pos_of_pos_of_lt_pi (by positivity) ht
  obtain ⟨h₁, h₂, _⟩ := round_derivs hL
  unfold Interior
  rw [h₂, h₁]
  refine ⟨mul_pos (div_pos hL hπ) h, mul_neg_of_neg_of_pos (neg_neg_of_pos (div_pos hπ hL)) h, ?_⟩
  have hh : cos (π / L * s) ^ 2 < 1 := by
    linarith [sin_sq_add_cos_sq (π / L * s), sq_pos_of_pos h]
  exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩

theorem round_pole (hL : 0 < L) : Pole (roundProfile L) := by
  obtain ⟨h₁, _, h₃⟩ := round_derivs hL
  refine ⟨?_, by simp [roundProfile], by simp [h₁], ?_⟩
  · exact Eventually.of_forall fun x => by simp [roundProfile]
  · rw [h₃]
    simp only [mul_zero, cos_zero, mul_one]
    have hπ := pi_pos
    exact neg_neg_of_pos (by positivity)

/-- From the opposite pole the round profile is the same inward function. -/
theorem round_reverse (hL : 0 < L) : (fun x => roundProfile L (L - x)) = roundProfile L := by
  funext x
  unfold roundProfile
  rw [mul_sub, div_mul_cancel₀ _ hL.ne', sin_pi_sub]

theorem return_to_round {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hL : 0 < L) (ht : 0 ≤ τ) (ht' : τ ≤ 1)
    (hn : Pole f) (hs : Pole (fun x => f (L - x)))
    (hi : ∀ x ∈ Set.Ioo 0 L, Interior f x) :
    let w := path τ f (roundProfile L)
    Pole w ∧ Pole (fun x => w (L - x)) ∧ ∀ x ∈ Set.Ioo 0 L, Interior w x := by
  have hg := round_smooth L
  have hp := round_pole hL
  refine ⟨path_pole hf hg ht ht' hn hp, ?_, ?_⟩
  · have hrev : ContDiff ℝ ∞ (fun x => f (L - x)) := by fun_prop
    change Pole (path τ (fun x => f (L - x)) (fun x => roundProfile L (L - x)))
    rw [round_reverse hL]
    exact path_pole hrev hg ht ht' hs hp
  · exact fun x hx => path_interior hf hg ht ht' (hi x hx) (round_interior hL hx.1 hx.2)

theorem path_ends (f g : ℝ → ℝ) : path 0 f g = f ∧ path 1 f g = g := by
  constructor <;> funext x <;> simp [path, blend]

#print axioms seam_neighborhood
#print axioms flatten_profile
#print axioms path_smooth
#print axioms cometric_quadratic
#print axioms inverse_smooth
#print axioms inverse_joint_smooth
#print axioms return_to_round

end Diameter.Return
