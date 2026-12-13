import Formal.PoleChart
import Formal.MarkedDouble
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Smooth change from the marked disk charts to the Cartesian pole metric

The disk coordinate z has norm given by inward arclength. We change
coordinates by z ↦ sinc(k‖z‖) z. The power series is in k²‖z‖², so no
derivative of the norm at zero occurs.
-/
noncomputable section
open Real Filter Topology FormalMultilinearSeries
open scoped Nat ContDiff NNReal ENNReal
namespace Diameter.PoleChange

private def coefficients (n : ℕ) : ℝ := (-1 : ℝ)^n / ↑(2*n+1)!

private def series : ℝ → ℝ := ofScalarsSum coefficients

theorem sinc_series (r : ℝ) : sinc r = series (r^2) := by
  by_cases hr : r = 0
  · simp [hr, series, ofScalarsSum_zero, coefficients]
  rw [sinc_of_ne_zero hr, series, ofScalars_sum_eq, sin_eq_tsum, ← tsum_div_const]
  refine tsum_congr fun n => ?_
  rw [smul_eq_mul, coefficients, pow_add, pow_one, pow_mul]
  field_simp

private theorem series_analytic : AnalyticAt ℝ series 0 := by
  let p := ofScalars ℝ coefficients
  have hp : 0 < p.radius := by
    refine lt_of_lt_of_le (by norm_num : (0 : ℝ≥0∞) < ↑(1 : ℝ≥0))
      (p.le_radius_of_bound 1 ?_)
    intro n
    dsimp only [p]
    rw [ofScalars_norm, NNReal.coe_one, one_pow, mul_one, coefficients,
      norm_div, norm_pow, norm_neg, norm_one, one_pow, Real.norm_natCast]
    exact div_le_self zero_le_one (by exact_mod_cast Nat.factorial_pos (2*n+1))
  exact (p.hasFPowerSeriesOnBall hp).analyticAt

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {k s : ℝ}

def scale (k : ℝ) (z : E) : ℝ := sinc (k * ‖z‖)

def change (k : ℝ) (z : E) : E := scale k z • z

omit [InnerProductSpace ℝ E] in
@[simp] theorem scale_zero (k : ℝ) : scale k (0 : E) = 1 := by simp [scale]
@[simp] theorem change_zero (k : ℝ) : change k (0 : E) = 0 := by simp [change]

theorem analytic_scale (k : ℝ) : ContDiffAt ℝ ω (scale k) (0 : E) := by
  have hh : ContDiffAt ℝ ω (fun z : E => k^2 * ‖z‖^2) 0 :=
    contDiffAt_const.mul (contDiffAt_id.norm_sq ℝ)
  have hg : ContDiffAt ℝ ω series (k^2 * ‖(0 : E)‖^2) := by
    simpa using (series_analytic.contDiffAt (n := ω))
  have he : scale k = fun z : E => series (k^2 * ‖z‖^2) := by
    funext z
    rw [scale, sinc_series, mul_pow]
  rw [he]
  exact hg.comp (f := fun z : E => k^2 * ‖z‖^2) 0 hh

theorem analytic_change (k : ℝ) : ContDiffAt ℝ ω (change k) (0 : E) :=
  (analytic_scale k).smul contDiffAt_id

theorem derivative (k : ℝ) :
    HasFDerivAt (change k) (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) 0 := by
  have hs := ((analytic_scale (E := E) k).differentiableAt le_top).hasFDerivAt
  have h := hs.fun_smul (hasFDerivAt_id (𝕜 := ℝ) (0 : E))
  have he : scale k (0 : E) • ContinuousLinearMap.id ℝ E +
      (fderiv ℝ (scale k) (0 : E)).smulRight (0 : E) = ContinuousLinearMap.id ℝ E := by
    ext z
    simp
  rw [id_eq, he] at h
  exact h

/-- The transition is a local diffeomorphism through the center, with a
real analytic inverse germ. This applies in particular to Euclidean space. -/
theorem local_diffeomorphism [CompleteSpace E] (k : ℝ) :
    ∃ e : OpenPartialHomeomorph E E, (e : E → E) = change k ∧
      0 ∈ e.source ∧ 0 ∈ e.target ∧ ContDiffAt ℝ ω e 0 ∧ ContDiffAt ℝ ω e.symm 0 := by
  have hf := analytic_change (E := E) k
  have hd := derivative (E := E) k
  let e := hf.toOpenPartialHomeomorph (change k) hd le_top
  have ht : change k (0 : E) ∈ e.target := hf.image_mem_toOpenPartialHomeomorph_target hd le_top
  rw [change_zero] at ht
  refine ⟨e,rfl,hf.mem_toOpenPartialHomeomorph_source hd le_top,ht,hf,?_⟩
  have hi := hf.to_localInverse hd le_top
  rw [change_zero] at hi
  exact hi

theorem on_ray (hk : 0 < k) (hs : 0 ≤ s) {y : E} (hy : ‖y‖ = 1) :
    change k (s • y) = PoleChart.x k s • y := by
  rcases hs.eq_or_lt with h | h
  · simp [← h, PoleChart.x]
  rw [change, scale, norm_smul, Real.norm_eq_abs, abs_of_pos h, hy, mul_one,
    sinc_of_ne_zero (mul_pos hk h).ne', smul_smul, PoleChart.x]
  congr 1
  field_simp

open MarkedDouble

theorem north_chart (hk : 0 < k) {D : ℝ} (hD : 0 < D)
    (t : Set.Icc 0 D) (ht : t.val < D) (y : UnitSphere E) :
    change k (north E hD (collapse D (t,y))) = PoleChart.x k t.val • y.val := by
  rw [north_label hD t ht, on_ray hk t.property.1 (unit_norm y)]

theorem south_chart (hk : 0 < k) {D : ℝ} (hD : 0 < D) (m : Mark E)
    (t : Set.Icc 0 D) (ht : 0 < t.val) (y : UnitSphere E) :
    change k (south hD m (collapse D (t,y))) =
      PoleChart.x k (D-t.val) • m.σ y.val := by
  rw [south_label hD m t ht, on_ray hk (sub_nonneg.mpr t.property.2) (m.norm_σ _ (unit_norm y))]

#print axioms analytic_change
#print axioms derivative
#print axioms local_diffeomorphism
#print axioms north_chart
#print axioms south_chart

end Diameter.PoleChange
