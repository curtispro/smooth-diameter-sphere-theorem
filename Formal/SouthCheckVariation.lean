import Formal.BandLimit
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Radial variation and angular displacement estimates for arbitrary C¹
polar arcs. The proof uses an arbitrary subinterval of the parameter set
and requires neither monotonicity nor existence of minimizing arcs. -/
noncomputable section
open Filter Topology Real Set
open scoped RealInnerProductSpace ContDiff
namespace Diameter.BandLimit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {θ : ℝ → ℝ} {Y : ℝ → E} {c γ a b s : ℝ}

theorem projected_displacement (h : ContDiff ℝ 1 Y) (hab : a ≤ b) :
    ‖Y b - Y a‖ ≤ ∫ t in a..b, ‖deriv Y t‖ := by
  let D := Y b - Y a
  have hc := h.continuous_deriv_one
  have hn := hc.norm.intervalIntegrable (μ := MeasureTheory.volume) a b
  by_cases hp : D = 0
  · rw [show Y b - Y a = 0 from hp,norm_zero]
    exact intervalIntegral.integral_nonneg hab (fun _ _ => norm_nonneg _)
  have hD := norm_pos_iff.mpr hp
  have hd (t : ℝ) : HasDerivAt (fun z => ⟪D,Y z⟫) ⟪D,deriv Y t⟫ t := by
    simpa using (hasDerivAt_const t D).inner ℝ ((h.differentiable le_rfl t).hasDerivAt)
  have hi : Continuous (fun t => ⟪D,deriv Y t⟫) := continuous_const.inner hc
  have hi' := hi.intervalIntegrable (μ := MeasureTheory.volume) a b
  have hv := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) hi'
  rw [← inner_sub_right, show Y b - Y a = D from rfl,real_inner_self_eq_norm_sq] at hv
  have hle : (∫ t in a..b, ⟪D,deriv Y t⟫) ≤ ∫ t in a..b, ‖D‖ * ‖deriv Y t‖ :=
    intervalIntegral.integral_mono_on hab hi' (hn.const_mul _)
      (fun _ _ => (le_abs_self _).trans (abs_real_inner_le_norm _ _))
  rw [hv,intervalIntegral.integral_const_mul,sq] at hle
  exact le_of_mul_le_mul_left hle hD

def polarSpeed (θ : ℝ → ℝ) (Y : ℝ → E) (c t : ℝ) :=
  speed 1 (link c (θ t)) (deriv θ t) ‖deriv Y t‖

theorem polarSpeed_cont (hθ : ContDiff ℝ 1 θ) (hY : ContDiff ℝ 1 Y) (c : ℝ) :
    Continuous (polarSpeed θ Y c) :=
  (((continuous_const.mul hθ.continuous_deriv_one).pow 2).add
    ((((link_cont c).comp hθ.continuous).mul hY.continuous_deriv_one.norm).pow 2)).sqrt

theorem polarSpeed_radial (θ : ℝ → ℝ) (Y : ℝ → E) (c t : ℝ) :
    |deriv θ t| ≤ polarSpeed θ Y c t := by
  unfold polarSpeed speed
  rw [one_mul,← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

theorem polarSpeed_angular (hc : 0 < c) (hγ : 0 < γ) (θ : ℝ → ℝ) (Y : ℝ → E)
    {t : ℝ} (ht : θ t ∈ band γ) :
    link c γ * ‖deriv Y t‖ ≤ polarSpeed θ Y c t := by
  have hl : link c γ ≤ link c (θ t) := mul_le_mul_of_nonneg_left (band_sin hγ ht) hc.le
  refine (mul_le_mul_of_nonneg_right hl (norm_nonneg _)).trans ?_
  refine (le_abs_self _).trans ?_
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))

theorem radial_interval (hθ : ContDiff ℝ 1 θ) (hY : ContDiff ℝ 1 Y) (c : ℝ)
    (hab : a ≤ b) :
    |θ b - θ a| ≤ ∫ t in a..b, polarSpeed θ Y c t := by
  have h := projected_displacement hθ hab
  rw [Real.norm_eq_abs] at h
  refine h.trans (intervalIntegral.integral_mono_on hab
    (hθ.continuous_deriv_one.norm.intervalIntegrable _ _)
    ((polarSpeed_cont hθ hY c).intervalIntegrable _ _) ?_)
  intro t _
  rw [Real.norm_eq_abs]
  exact polarSpeed_radial _ _ _ _

theorem radial_variation (hθ : ContDiff ℝ 1 θ) (hY : ContDiff ℝ 1 Y) (c : ℝ)
    (hs : s ∈ Icc (0:ℝ) 1) :
    |θ s - θ 0| + |θ 1 - θ s| ≤ ∫ t in (0:ℝ)..1, polarSpeed θ Y c t := by
  have hi := polarSpeed_cont hθ hY c
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi.intervalIntegrable 0 s)
    (hi.intervalIntegrable s 1)]
  exact add_le_add (radial_interval hθ hY c hs.1) (radial_interval hθ hY c hs.2)

theorem angular_interval (hθ : ContDiff ℝ 1 θ) (hY : ContDiff ℝ 1 Y)
    (hc : 0 < c) (hγ : 0 < γ) (hab : a ≤ b)
    (hs : ∀ t ∈ Icc a b, θ t ∈ band γ) :
    link c γ * ‖Y b - Y a‖ ≤ ∫ t in a..b, polarSpeed θ Y c t := by
  obtain ⟨h₁,h₂⟩ := hs a (left_mem_Icc.mpr hab)
  have hg := sin_pos_of_pos_of_lt_pi hγ (by linarith)
  refine (mul_le_mul_of_nonneg_left (projected_displacement hY hab)
    (mul_pos hc hg).le).trans ?_
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on hab
    ((continuous_const.mul hY.continuous_deriv_one.norm).intervalIntegrable _ _)
    ((polarSpeed_cont hθ hY c).intervalIntegrable _ _)
    (fun t ht => polarSpeed_angular hc hγ θ Y (hs t ht))

#print axioms radial_variation
#print axioms angular_interval
end Diameter.BandLimit
