import Formal.SuspensionDimension
import Formal.AngularHausdorff
import Formal.CommonSuspension

/-!
# Finiteness of the full-dimensional Hausdorff measure

The radial parametrization is Lipschitz and the closed Euclidean ball of
radius π suffices to cover the entire limit, including both tips.
-/
noncomputable section
open Real Set Module MeasureTheory
open scoped RealInnerProductSpace NNReal ENNReal MeasureTheory
namespace Diameter
open MarkedDouble
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Nontrivial E] {X : Type} [MetricSpace X] {c : ℝ}

namespace Suspension

omit [MetricSpace X] in
theorem disk_cover (F : Double E π ≃ X) :
    (F ∘ disk pi_pos) '' Metric.closedBall (0 : E) π = univ := by
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨p,rfl⟩ := F.surjective x
  obtain ⟨⟨t,y⟩,rfl⟩ := collapse_surjective π p
  refine ⟨t.val • y.val,?_,?_⟩
  · rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg t.property.1,unit_norm,mul_one]
    exact t.property.2
  apply congrArg F
  apply Subtype.ext
  simp only [disk,collapse,norm_smul,Real.norm_eq_abs,abs_of_nonneg t.property.1,
    unit_norm,mul_one,min_eq_left t.property.2,smul_smul,mul_comm (π-t.val) t.val]

theorem measure_finite [FiniteDimensional ℝ E] (F : Double E π ≃ X)
    (he : ∀ x y, dist (F x) (F y) = D c x y) :
    AngularProof.intrinsicMeasure (finrank ℝ E) X < ⊤ := by
  letI := borel E
  letI : BorelSpace E := ⟨rfl⟩
  letI := borel X
  letI : BorelSpace X := ⟨rfl⟩
  have h := (disk_lipschitz F he).hausdorffMeasure_image_le
    (show 0 ≤ (finrank ℝ E:ℝ) by positivity) (Metric.closedBall (0:E) π)
  rw [disk_cover,ENNReal.rpow_natCast] at h
  exact h.trans_lt (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top)
    (isCompact_closedBall (0:E) π).measure_lt_top)

#print axioms disk_cover
#print axioms measure_finite
end Suspension

namespace AngularProof.Common
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ E] {I : Type*} [Nonempty I] {marks : I → Mark E}
  {paths : ∀ i, Angular (marks i)} {b : ℕ → Schedule} {T : ℝ}
  (h : Common paths V b c T)

theorem limit_finite : intrinsicMeasure (finrank ℝ E) h.Limit < ⊤ :=
  Suspension.measure_finite (h.modelHomeo (Suspension.D c) h.uniform h.distinct).toEquiv
    (h.distance_at (Suspension.D c) h.uniform h.distinct)

#print axioms limit_finite
end AngularProof.Common
end Diameter
