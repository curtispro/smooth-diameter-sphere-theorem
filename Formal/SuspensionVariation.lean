import Formal.SuspensionCost
import Formal.SouthCheckVariation

/-! Every polar arc controls its entire radial excursion. On a compact
band it also controls the difference between its angular labels. -/
noncomputable section
open Real Set
namespace Diameter.Suspension
open MarkedDouble BandLimit

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem level_atAngle (a : Arc E) (t : ℝ) : level (atAngle a t) = a.θ t := rfl

theorem variation (a : Arc E) (c : ℝ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    |a.θ s - a.θ 0| + |a.θ 1 - a.θ s| ≤ cost c a :=
  radial_variation a.thetaC a.labelC c hs

theorem displacement (a : Arc E) (c : ℝ) : |a.θ 1 - a.θ 0| ≤ cost c a :=
  radial_interval a.thetaC a.labelC c zero_le_one

theorem angular (a : Arc E) {c γ : ℝ} (hc : 0 < c) (hγ : 0 < γ) (h : InBand a γ) :
    link c γ * ‖a.Y 1 - a.Y 0‖ ≤ cost c a :=
  angular_interval a.thetaC a.labelC hc hγ zero_le_one h

theorem escape (a : Arc E) (c : ℝ) {γ : ℝ} (h : ¬ InBand a γ) :
    north (atAngle a 0) (atAngle a 1) ≤ cost c a + 2 * γ ∨
    south (atAngle a 0) (atAngle a 1) ≤ cost c a + 2 * γ := by
  unfold InBand at h
  push Not at h
  obtain ⟨t,ht,he⟩ := h
  have hv := variation a c ht
  by_cases hlo : a.θ t < γ
  · left
    rw [north,level_atAngle,level_atAngle]
    linarith [neg_le_abs (a.θ t - a.θ 0),le_abs_self (a.θ 1 - a.θ t)]
  · right
    have hhi : π - γ < a.θ t := lt_of_not_ge (fun h' => he ⟨le_of_not_gt hlo,h'⟩)
    rw [south,level_atAngle,level_atAngle]
    linarith [le_abs_self (a.θ t - a.θ 0),neg_le_abs (a.θ 1 - a.θ t)]

#print axioms variation
#print axioms angular
#print axioms escape
end Diameter.Suspension
