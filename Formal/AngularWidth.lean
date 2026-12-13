import Formal.AngularTrial
import Formal.QuotCheckBand
import Formal.AngularSequence

/-!
# A uniform multiplicative estimate on the middle annulus

When both endpoints are in [π/4,3π/4], either pole route in angular
units costs at least π/2. The cap error 2γ, with γ=π/16, can then be
absorbed into a multiplicative constant. This gives a Lipschitz estimate
even at arbitrarily small distances, unlike an additive distortion bound.
-/
noncomputable section
open Real Filter Topology Set Module
open scoped RealInnerProductSpace ContDiff
namespace Diameter.Suspension
open MarkedDouble BandLimit AngularProof

private lemma pole_absorb {d k r : ℝ} (hk : 0 < k) (hk' : k ≤ 1+1) (hd : 0 ≤ d)
    (hr : π/2 ≤ r) (hu : r/k ≤ d + 2*(π/16)) : r ≤ 4*d := by
  have h := ((div_le_iff₀ hk).mp hu).trans
    (mul_le_mul_of_nonneg_left hk' (by positivity : 0 ≤ d + 2*(π/16)))
  linarith

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] {m : Mark E} (g : Angular m) (b : Schedule)

theorem middle_bound (hk : 1 < b.k) (h : Fits b.c b.k b.scale b.T (π/16) 1)
    {x y : Double E π} (hx : level x ∈ band (π/4)) (hy : level y ∈ band (π/4)) :
    D b.c x y ≤ 4 * dist ((correspondence g b).symm x) ((correspondence g b).symm y) := by
  let d := dist ((correspondence g b).symm x) ((correspondence g b).symm y)
  have hh (δ : ℝ) (hδ : 0 < δ) : D b.c x y ≤ 4*(d + δ + 0) := by
    have hn : 0 ≤ d + δ := add_nonneg dist_nonneg hδ.le
    have ht := trial_alternative g b hk (show 0 < π/16 by positivity)
      (fun θ hu => (h.2 θ hu).1) x y hδ
    rw [add_zero]
    rcases ht with h₁|h₂|⟨a,ha,hx',hy',hl⟩
    · exact (le_north _ _ _).trans (pole_absorb b.hk h.1 hn
        (by unfold north; linarith [hx.1,hy.1]) h₁)
    · exact (le_south _ _ _).trans (pole_absorb b.hk h.1 hn
        (by unfold south; linarith [hx.2,hy.2]) h₂)
    · have hu := (le_cost b.c a).trans (trial_cost b hk zero_lt_one h a ha).2
      rw [hx',hy'] at hu
      change trial b a ≤ d + δ at hl
      linarith only [hn,hu,hl]
  simpa only [add_zero] using approx_cost (by norm_num : (0:ℝ) < 4) hh

theorem middle_actual (hk : 1 < b.k) (h : Fits b.c b.k b.scale b.T (π/16) 1)
    {x y : Actual g b} (hx : level (correspondence g b x) ∈ band (π/4))
    (hy : level (correspondence g b y) ∈ band (π/4)) :
    D b.c (correspondence g b x) (correspondence g b y) ≤ 4 * dist x y := by
  simpa only [Equiv.symm_apply_apply] using middle_bound g b hk h hx hy

#print axioms middle_actual
end Diameter.Suspension
