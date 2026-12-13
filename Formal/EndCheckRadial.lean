import Formal.GlobalProfiles
import Formal.PoleChart
import Formal.Smoothing
import Mathlib.Analysis.Calculus.DSlope

/-!
# Smooth radial lifts of one-variable even germs

Divided differences are integrals of derivatives, including at zero.
Repeated differentiation under this fixed compact integral shows that
division of a smooth germ vanishing at zero by its argument is smooth.
For an even germ the radial lift then has a smooth gradient, even at zero.
-/

noncomputable section
open Real MeasureTheory Set Filter Topology Metric
open scoped ContDiff RealInnerProductSpace
namespace Diameter.EndCheck
variable {f : ℝ → ℝ}

private def avg (n : ℕ) (f : ℝ → ℝ) (x : ℝ) :=
  ∫ u in (Icc (0:ℝ) 1), u^n * f (u*x)

private theorem avg_deriv (hf : ContDiff ℝ ∞ f) (n : ℕ) (x : ℝ) :
    HasDerivAt (avg n f) (avg (n+1) (deriv f) x) x := by
  let μ := volume.restrict (Icc (0:ℝ) 1)
  haveI : IsFiniteMeasure μ := by unfold μ; infer_instance
  have hd := (contDiff_infty_iff_deriv.mp hf).2.continuous
  have hc (y : ℝ) : Continuous (fun u => u^n * f (u*y)) :=
    (continuous_id.pow n).mul (hf.continuous.comp (continuous_id.mul continuous_const))
  have hc' : Continuous (fun p : ℝ × ℝ => p.2^(n+1) * deriv f (p.2*p.1)) :=
    (continuous_snd.pow _).mul (hd.comp (continuous_snd.mul continuous_fst))
  obtain ⟨C,hC⟩ := ((isCompact_closedBall x 1).prod
    (isCompact_Icc (a := (0:ℝ)) (b := 1))).exists_bound_of_continuousOn hc'.continuousOn
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := fun y u => u^n * f (u*y))
    (F' := fun y u => u^(n+1) * deriv f (u*y)) (bound := fun _ => C)
    (x₀ := x) zero_lt_one (Eventually.of_forall fun y => (hc y).aestronglyMeasurable)
    ((hc x).integrableOn_Icc) ?_ ?_ (integrable_const _) ?_).2
  · exact (hc'.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0:ℝ)) (b := 1))]
      with u hu
    exact fun y hy => hC (y,u) ⟨ball_subset_closedBall hy,hu⟩
  · refine Eventually.of_forall fun u y _ => ?_
    have h := (hf.differentiable (by simp) (u*y)).hasDerivAt
    exact ((h.comp y ((hasDerivAt_id' y).const_mul u)).const_mul (u^n)).congr_deriv
      (by dsimp; rw [pow_succ]; ring)

private theorem avg_smooth (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    ContDiff ℝ ∞ (avg n f) := by
  apply contDiff_infty.mpr
  intro k
  induction k generalizing f n with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact (show Differentiable ℝ (avg n f) from
      fun x => (avg_deriv hf n x).differentiableAt).continuous
  | succ k ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨fun x => (avg_deriv hf n x).differentiableAt, by simp, ?_⟩
    rw [show deriv (avg n f) = avg (n+1) (deriv f) from funext fun x => (avg_deriv hf n x).deriv]
    exact ih (contDiff_infty_iff_deriv.mp hf).2 _

def quotient (f : ℝ → ℝ) := dslope f 0

@[simp] theorem quotient_zero (f : ℝ → ℝ) : quotient f 0 = deriv f 0 := dslope_same _ _

theorem cancel (f : ℝ → ℝ) (x : ℝ) : x * quotient f x = f x - f 0 := by
  simpa [quotient] using sub_smul_dslope f 0 x

theorem quotient_smooth (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (quotient f) := by
  have hd := (contDiff_infty_iff_deriv.mp hf).2
  suffices quotient f = avg 0 (deriv f) by rw [this]; exact avg_smooth hd _
  funext x
  simp only [avg,pow_zero,one_mul,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (zero_le_one : (0:ℝ) ≤ 1)]
  by_cases hx : x = 0
  · simp [hx]
  apply mul_left_cancel₀ hx
  rw [cancel, ← intervalIntegral.integral_const_mul]
  have hh : Continuous (fun u => x * deriv f (u*x)) :=
    continuous_const.mul (hd.continuous.comp (continuous_id.mul continuous_const))
  have ht := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun u => f (u*x)) (f' := fun u => x * deriv f (u*x)) (a := 0) (b := 1)
    (fun u _ => (((hf.differentiable (by simp)) (u*x)).hasDerivAt.comp u
      ((hasDerivAt_id' u).mul_const x)).congr_deriv (by ring)) (hh.intervalIntegrable _ _)
  simpa using ht.symm

def EvenGerm (f : ℝ → ℝ) : Prop := ∀ᶠ x in 𝓝 0, f (-x) = f x
def OddGerm (f : ℝ → ℝ) : Prop := ∀ᶠ x in 𝓝 0, f (-x) = -f x

theorem EvenGerm.derivative (he : EvenGerm f) (hf : ContDiff ℝ ∞ f) :
    OddGerm (deriv f) := by
  have hh : (fun x => f (-x)) =ᶠ[𝓝 0] f := he
  filter_upwards [hh.deriv] with x hx
  have h := ((hf.differentiable (by simp)) (-x)).hasDerivAt.comp x (hasDerivAt_id' x).neg
  have ha : deriv f (-x) * -1 = deriv f x := h.deriv.symm.trans hx
  linarith

theorem EvenGerm.at_zero (he : EvenGerm f) (hf : ContDiff ℝ ∞ f) : deriv f 0 = 0 := by
  have h := (he.derivative hf : ∀ᶠ x in 𝓝 (0:ℝ), deriv f (-x) = -deriv f x).self_of_nhds
  rw [neg_zero] at h
  linarith

theorem EvenGerm.quot (he : EvenGerm f) (hf : ContDiff ℝ ∞ f) :
    OddGerm (quotient f) := by
  unfold EvenGerm at he
  filter_upwards [he] with x hx
  by_cases h : x = 0
  · simp [h,EvenGerm.at_zero he hf]
  apply mul_left_cancel₀ h
  linarith [cancel f x, cancel f (-x)]

theorem OddGerm.quot (ho : OddGerm f) : EvenGerm (quotient f) := by
  unfold OddGerm at ho
  have h₀ := ho.self_of_nhds
  rw [neg_zero] at h₀
  filter_upwards [ho] with x hx
  by_cases h : x = 0
  · simp [h]
  apply mul_left_cancel₀ h
  linarith [cancel f x, cancel f (-x)]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem norm_derivative (x : E) (h : x ≠ 0) :
    HasFDerivAt (fun y : E => ‖y‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
  have hc : ContDiffAt ℝ 1 (fun y : E => ‖y‖) x := contDiffAt_id.norm ℝ h
  have hd := hc.differentiableAt le_rfl
  have hh := hd.hasFDerivAt.fun_mul hd.hasFDerivAt
  have hu := (show HasFDerivAt (fun y : E => ‖y‖ * ‖y‖) (2 • innerSL ℝ x) x from
    by simpa only [sq] using (hasStrictFDerivAt_norm_sq x).hasFDerivAt)
  have hu' := hh.unique hu
  refine hd.hasFDerivAt.congr_fderiv ?_
  ext y
  have h₁ := DFunLike.congr_fun hu' y
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    two_smul] at h₁ ⊢
  field_simp [norm_ne_zero_iff.mpr h]
  linarith

set_option synthInstance.maxHeartbeats 100000 in
theorem EvenGerm.radial_derivative (he : EvenGerm f) (hf : ContDiff ℝ ∞ f) (x : E) :
    HasFDerivAt (fun z : E => f ‖z‖) (quotient (deriv f) ‖x‖ • innerSL ℝ x) x := by
  rcases eq_or_ne x 0 with rfl|hx
  · have h := (hf.differentiable (by simp) 0).hasDerivAt
    rw [he.at_zero hf] at h
    have h' := hasFDerivAt_iff_tendsto.mp h.hasFDerivAt
    have hn : Tendsto (fun z : E => ‖z‖) (𝓝 0) (𝓝 0) := by
      simpa using continuous_norm.tendsto (0:E)
    apply hasFDerivAt_iff_tendsto.mpr
    simpa [Function.comp_def] using h'.comp hn
  · have hd := (hf.differentiable (by simp) ‖x‖).hasDerivAt
    refine (hd.comp_hasFDerivAt x (norm_derivative x hx)).congr_fderiv ?_
    rw [smul_smul,show deriv f ‖x‖ * ‖x‖⁻¹ = quotient (deriv f) ‖x‖ from ?_]
    rw [← div_eq_mul_inv, div_eq_iff (norm_ne_zero_iff.mpr hx), mul_comm, cancel, he.at_zero hf,
      sub_zero]

theorem EvenGerm.radial (he : EvenGerm f) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun z : E => f ‖z‖) := by
  apply contDiff_infty.mpr
  intro n
  induction n generalizing f with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact hf.continuous.comp continuous_norm
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun x => (he.radial_derivative hf x).differentiableAt, by simp, ?_⟩
    rw [show fderiv ℝ (fun z : E => f ‖z‖) =
        (fun z : E => quotient (deriv f) ‖z‖ • innerSL ℝ z) from
        funext fun x => (he.radial_derivative hf x).fderiv]
    exact (ih (he.derivative hf).quot (quotient_smooth
      (contDiff_infty_iff_deriv.mp hf).2)).smul (innerSL ℝ).contDiff

#print axioms quotient_smooth
#print axioms EvenGerm.radial
end Diameter.EndCheck
