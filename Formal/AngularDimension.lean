import Formal.AngularFinite
import Formal.AngularNoncollapse
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Exact Hausdorff dimension of the approximating metrics

The compact-manifold chart bound gives finiteness individually. The
uniformly positive lower bound applies simultaneously to all markings
along the same tail of the schedules.
-/
noncomputable section
open Filter MeasureTheory Set Module
open scoped ENNReal NNReal MeasureTheory
namespace Diameter.AngularProof
open MarkedDouble
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

theorem dimension_of_measure {X : Type} [MetricSpace X] {d : ℕ}
    (hp : 0 < intrinsicMeasure d X) (hf : intrinsicMeasure d X < ⊤) :
    dimH (univ : Set X) = (d:ℝ≥0∞) := by
  letI := borel X
  letI : BorelSpace X := ⟨rfl⟩
  rw [← ENNReal.coe_natCast]
  refine dimH_of_hausdorffMeasure_ne_zero_ne_top ?_ ?_ <;> rw [NNReal.coe_natCast]
  · exact hp.ne'
  · exact hf.ne

namespace Common
variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ E] [Nontrivial E]
  {I : Type*} {marks : I → Mark E} {paths : ∀ i, Angular (marks i)}
  {b : ℕ → Schedule} {c T : ℝ}

theorem actual_dimensions (h : Common paths V b c T) :
    ∀ᶠ n in atTop, ∀ i, dimH (univ : Set (Actual (paths i) (b n))) =
      (finrank ℝ E : ℝ≥0∞) := by
  obtain ⟨v,hv,hb⟩ := h.noncollapse
  filter_upwards [hb] with n hn i
  exact dimension_of_measure ((ENNReal.ofReal_pos.mpr hv).trans_le (hn i))
    (actual_finite _ _)

#print axioms actual_dimensions
end Common
end Diameter.AngularProof
