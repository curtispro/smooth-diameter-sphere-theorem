import Formal.TwistAnnulus
import Formal.SuspensionDimension
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Lower bound for the Hausdorff dimension of the limit

The Lipschitz map of the equatorial band covers a Euclidean open annulus.
No regularity theory for singular metric limits is needed.
-/

noncomputable section
open Real Set
open scoped RealInnerProductSpace ENNReal
namespace Diameter.Suspension
open MarkedDouble AngularProof

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] {c : ℝ}

theorem dim_ge {X : Type} [MetricSpace X] (F : Double E π ≃ X)
    (he : ∀ x y, dist (F x) (F y) = D c x y) (hc : 0 < c) :
    (Module.finrank ℝ E : ℝ≥0∞) ≤ dimH (univ : Set X) := by
  have hγ : 0 < π/4 := by positivity
  have hγ' : π/4 < π/2 := by linarith [pi_pos]
  have hl : LipschitzOnWith ⟨annulusConst c,(annulusConst_pos hc).le⟩
      (AngularProof.read F.symm) (zone F.symm (π/4)) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    have h := read_dist F.symm hc hx hy
    rw [← he,F.apply_symm_apply,F.apply_symm_apply] at h
    exact h
  calc
    _ = dimH {z : E | ‖z‖ ∈ Ioo (π/4) (π-π/4)} :=
      (Real.dimH_of_nonempty_interior (annulus_nonempty hγ hγ')).symm
    _ ≤ _ := dimH_mono (reads F.symm hγ hγ')
    _ ≤ _ := hl.dimH_image_le
    _ ≤ _ := dimH_mono (subset_univ _)

theorem dim_eq {X : Type} [MetricSpace X] (F : Double E π ≃ X)
    (he : ∀ x y, dist (F x) (F y) = D c x y) (hc : 0 < c) :
    dimH (univ : Set X) = (Module.finrank ℝ E : ℝ≥0∞) :=
  le_antisymm (dim_le F he) (dim_ge F he hc)

#print axioms dim_eq
#print axioms dim_ge
end Diameter.Suspension
