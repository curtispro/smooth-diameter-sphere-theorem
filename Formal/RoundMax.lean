import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith

/-!
# Smooth positive part for the profile join

An increasing transition, centered at zero, integrates to a convex function
equal to the positive part off the interval [-τ,τ]. Its reflection identity
fixes the additive constant on the positive side.
-/

noncomputable section
open scoped ContDiff
namespace Diameter.RoundMax

variable {τ x : ℝ}

def step (τ x : ℝ) : ℝ := Real.smoothTransition ((x / τ + 1) / 2)

def H (τ x : ℝ) : ℝ := ∫ v in -τ..x, step τ v

theorem step_smooth (hτ : 0 < τ) : ContDiff ℝ ∞ (step τ) := by
  have hd : ContDiff ℝ ∞ (fun x : ℝ => x / τ) :=
    contDiff_id.div contDiff_const (fun _ => hτ.ne')
  exact (Real.smoothTransition.contDiff (n := ⊤)).comp
    (f := fun x : ℝ => (x / τ + 1) / 2) ((hd.add contDiff_const).div_const 2)

theorem step_mono (hτ : 0 < τ) : Monotone (step τ) := by
  intro a b hab
  apply Real.smoothTransition.monotone
  linarith only [div_le_div_of_nonneg_right hab hτ.le]

theorem step_range (τ x : ℝ) : 0 ≤ step τ x ∧ step τ x ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem step_low (hτ : 0 < τ) (hx : x ≤ -τ) : step τ x = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have h : x / τ ≤ -1 := (div_le_iff₀ hτ).mpr (by simpa using hx)
  linarith

theorem step_symmetry (τ x : ℝ) : step τ x + step τ (-x) = 1 := by
  let y := (x / τ + 1) / 2
  have he : (-x / τ + 1) / 2 = 1-y := by unfold y; ring
  unfold step
  rw [he]
  change Real.smoothTransition y + Real.smoothTransition (1-y) = 1
  rw [Real.smoothTransition, Real.smoothTransition, sub_sub_cancel, add_comm
    (expNegInvGlue (1-y)) (expNegInvGlue y), ← add_div,
    div_self (Real.smoothTransition.pos_denom y).ne']

theorem derivative (hτ : 0 < τ) (x : ℝ) : HasDerivAt (H τ) (step τ x) x := by
  have hc := (step_smooth hτ).continuous
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem deriv_H (hτ : 0 < τ) : deriv (H τ) = step τ :=
  funext fun x => (derivative hτ x).deriv

theorem smooth (hτ : 0 < τ) : ContDiff ℝ ∞ (H τ) := by
  refine contDiff_infty_iff_deriv.mpr ⟨fun x => (derivative hτ x).differentiableAt, ?_⟩
  rw [deriv_H hτ]
  exact step_smooth hτ

theorem slopes (hτ : 0 < τ) (x : ℝ) :
    0 ≤ deriv (H τ) x ∧ deriv (H τ) x ≤ 1 ∧ 0 ≤ deriv (deriv (H τ)) x := by
  rw [deriv_H hτ]
  exact ⟨(step_range τ x).1,(step_range τ x).2,(step_mono hτ).deriv_nonneg⟩

theorem low (hτ : 0 < τ) (hx : x ≤ -τ) : H τ x = 0 := by
  unfold H
  conv_rhs => rw [← intervalIntegral.integral_zero (a := -τ) (b := x) (μ := MeasureTheory.volume)]
  apply intervalIntegral.integral_congr
  intro v hv
  exact step_low hτ (le_trans hv.2 (max_le le_rfl hx))

/-- Symmetry of the transition makes the two tails fit exactly. -/
theorem reflection (hτ : 0 < τ) (x : ℝ) : H τ x - H τ (-x) = x := by
  let G := fun t => H τ t - H τ (-t)
  have hg (t : ℝ) : HasDerivAt G 1 t := by
    have hn := (derivative hτ (-t)).comp t (hasDerivAt_neg t)
    refine ((derivative hτ t).sub hn).congr_deriv ?_
    linarith only [step_symmetry τ t]
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := x) (f := G) (f' := fun _ => (1 : ℝ))
    (fun t _ => hg t) intervalIntegrable_const
  simpa [G] using hi.symm

theorem high (hτ : 0 < τ) (hx : τ ≤ x) : H τ x = x := by
  simpa [low hτ (neg_le_neg hx)] using reflection hτ x

theorem increasing (hτ : 0 < τ) : Monotone (H τ) :=
  monotone_of_hasDerivAt_nonneg (derivative hτ) (fun t => (step_range τ t).1)

theorem nonneg (hτ : 0 < τ) (x : ℝ) : 0 ≤ H τ x := by
  rcases le_total x (-τ) with h | h
  · exact (low hτ h).ge
  · exact (low hτ le_rfl).ge.trans (increasing hτ h)

theorem bounds (hτ : 0 < τ) (x : ℝ) :
    max x 0 ≤ H τ x ∧ H τ x ≤ max x 0 + τ := by
  have h0 := (increasing hτ hτ.le).trans (high hτ le_rfl).le
  have he := reflection hτ x
  constructor
  · exact max_le (by linarith only [he, nonneg hτ (-x)]) (nonneg hτ x)
  · rcases le_total x 0 with h | h
    · rw [max_eq_right h, zero_add]
      exact (increasing hτ h).trans h0
    · rw [max_eq_left h]
      linarith only [he, (increasing hτ (neg_nonpos.mpr h)).trans h0]

end Diameter.RoundMax
