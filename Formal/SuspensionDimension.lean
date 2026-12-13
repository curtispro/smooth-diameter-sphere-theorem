import Formal.SuspensionDisk
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-! # Hausdorff dimension upper bound via the radial parametrization -/
noncomputable section
open Real Set Module
open scoped ENNReal NNReal
namespace Diameter.Suspension
open MarkedDouble
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] {c : ℝ}

theorem disk_lipschitz (F : Double E π ≃ X)
    (he : ∀ x y, dist (F x) (F y) = D c x y) :
    LipschitzWith ⟨3+|c|,by positivity⟩ (F ∘ disk pi_pos) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Function.comp_apply,Function.comp_apply,he,dist_comm x y,dist_eq_norm]
  exact disk_bound c x y

theorem dim_le [Nontrivial E] [FiniteDimensional ℝ E] (F : Double E π ≃ X)
    (he : ∀ x y, dist (F x) (F y) = D c x y) :
    dimH (univ : Set X) ≤ (finrank ℝ E : ℝ≥0∞) := by
  have h := (disk_lipschitz F he).dimH_range_le
  rw [Set.range_eq_univ.mpr (F.surjective.comp disk_surj),dimH_univ_eq_finrank E] at h
  exact h

#print axioms disk_lipschitz
#print axioms dim_le
end Diameter.Suspension
