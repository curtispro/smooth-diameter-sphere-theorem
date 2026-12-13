import Formal.AngularEscape
import Formal.AngularMotionTrial

/-!
# Near-minimizing angular trials with a sharp cap alternative

The trial is taken from the marked metric itself. One either pays a
controlled detour through one of the poles, or one obtains an angular
trial confined to the prescribed regular band. All three comparisons
have the same arbitrarily small positive tolerance.
-/
noncomputable section
open Real Filter Topology Set Module Bundle Manifold
open scoped RealInnerProductSpace ContDiff ENNReal
namespace Diameter.Suspension
open MarkedDouble ExplicitDisk BandLimit AngularProof
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1700000
set_option maxRecDepth 4200
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] {m : Mark E} (g : Angular m) (b : Schedule)
  {δ γ : ℝ}

theorem trial_alternative (hk : 1 < b.k) (hγ : 0 < γ)
    (hround : ∀ θ ∈ band γ, θ ∈ roundRegion b.k b.scale b.T)
    (x y : Double E π) (hδ : 0 < δ) :
    north x y / b.k ≤ dist ((correspondence g b).symm x) ((correspondence g b).symm y) + δ + 2*γ ∨
    south x y / b.k ≤ dist ((correspondence g b).symm x) ((correspondence g b).symm y) + δ + 2*γ ∨
    ∃ a : Arc E, InBand a γ ∧ atAngle a 0 = x ∧ atAngle a 1 = y ∧
      trial b a ≤ dist ((correspondence g b).symm x) ((correspondence g b).symm y) + δ := by
  letI := charts b.length_pos m
  letI := manifold b.length_pos m
  letI : RiemannianBundle (fun p : Double E b.L => TangentSpace 𝓘(ℝ,E) p) :=
    ⟨(metric g b).toRiemannianMetric⟩
  rcases near_band g b hk hγ x y hδ with h|h|⟨c,hc,hx,hy,hl,hθ⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  obtain ⟨a,ha,he,ht⟩ := to_arc g b c hc (fun t => hround _ (hθ t))
  refine Or.inr (Or.inr ⟨a,?_,?_,?_,?_⟩)
  · intro t _
    rw [ha]
    exact hθ t
  · exact (he 0).trans ((congrArg (correspondence g b) (hx 0 le_rfl)).trans
      ((correspondence g b).apply_symm_apply x))
  · exact (he 1).trans ((congrArg (correspondence g b) (hy 1 le_rfl)).trans
      ((correspondence g b).apply_symm_apply y))
  · exact (ENNReal.ofReal_lt_ofReal_iff'.mp (ht.trans_lt hl)).1.le

#print axioms trial_alternative
end Diameter.Suspension
