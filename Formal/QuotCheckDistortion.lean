import Formal.QuotCheckEstimate
import Formal.AngularTrial
import Formal.AngularMotionLift

/-!
# A uniform distortion estimate for the marked graph

Both distances are ambient distances. One is Mathlib's intrinsic
Riemannian distance for the marked metric. The other is the infimum of
the suspension costs. The proof uses arbitrary competitors for the
second and arbitrarily short approximations for the first.
-/
noncomputable section
open Real Filter Topology Set
open scoped RealInnerProductSpace ContDiff
namespace Diameter.Suspension
open MarkedDouble AngularProof BandLimit

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] {m : Mark E}

theorem distortion_bound (g : Angular m) (b : Schedule) {γ ε : ℝ}
    (hk : 1 < b.k) (hγ : 0 < γ) (he : 0 < ε) (h : Fits b.c b.k b.scale b.T γ ε)
    (x y : Double E π) :
    |dist ((correspondence g b).symm x) ((correspondence g b).symm y) - D b.c x y| ≤
      ε*π + (1+ε)*(2*γ) := by
  have hr : ∀ θ ∈ band γ, θ ∈ roundRegion b.k b.scale b.T := fun θ ht => (h.2 θ ht).1
  have hd := distance_from_arcs g b hk hγ he h
    (fun a ha => dist_le_trial g b a fun t ht => hr _ (ha t ht)) x y
  have hs := D_from_trial g b hk hγ he h x y
    (fun _ hδ => trial_alternative g b hk hγ hr x y hδ)
  have hp := (actualPolar g b hk).bound ((correspondence g b).symm x) ((correspondence g b).symm y)
  exact abs_sub_le_iff.mpr ⟨by linarith only [hd,mul_le_mul_of_nonneg_left (D_bound b.c x y) he.le],
    by linarith only [hs,mul_le_mul_of_nonneg_left hp he.le]⟩

#print axioms distortion_bound
end Diameter.Suspension
