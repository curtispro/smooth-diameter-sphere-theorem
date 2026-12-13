import Formal.QuotCheckBand
import Formal.SuspensionVariation

/-!
# Two-sided ambient distance estimates from costs on arcs

For each interior arc either the trial curve is available throughout
the regular band or a single omitted point controls a route through a
pole. Conversely a sufficiently short curve on the marked double
supplies a route through a pole or a trial arc. All estimates are
uniform in the endpoints, including both tips.
-/
noncomputable section
open Real Filter Topology Set
open scoped RealInnerProductSpace ContDiff
namespace Diameter.Suspension
open MarkedDouble AngularProof BandLimit

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] {m : Mark E} {γ ε : ℝ}
  (g : Angular m) (b : Schedule)

theorem distance_from_arcs (hk : 1 < b.k) (hγ : 0 < γ) (he : 0 < ε)
    (h : Fits b.c b.k b.scale b.T γ ε)
    (ht : ∀ a : Arc E, InBand a γ →
      dist ((correspondence g b).symm (atAngle a 0)) ((correspondence g b).symm (atAngle a 1)) ≤
        trial b a) (x y : Double E π) :
    dist ((correspondence g b).symm x) ((correspondence g b).symm y) ≤
      (1 + ε)*(D b.c x y + 2*γ) := by
  have hp : 0 < 1 + ε := by positivity
  obtain ⟨hn,hs⟩ := pole_bounds g b hk x y
  apply inf_cost hp (costs_nonempty b.c x y) rfl
  intro t ht'
  have pole (r : ℝ)
      (hr : dist ((correspondence g b).symm x) ((correspondence g b).symm y) ≤ r / b.k)
      (hr' : r ≤ t + 2*γ) :
      dist ((correspondence g b).symm x) ((correspondence g b).symm y) ≤ (1+ε)*(t + 2*γ) := by
    have h₀ : 0 ≤ r := (mul_nonneg dist_nonneg b.hk.le).trans ((le_div_iff₀ b.hk).mp hr)
    have h₁ := (div_le_self h₀ hk.le).trans hr'
    exact (hr.trans h₁).trans (le_mul_of_one_le_left (h₀.trans hr') (by linarith))
  rcases ht' with rfl | rfl | ⟨a,hx,hy,rfl⟩
  · exact pole _ hn (by linarith)
  · exact pole _ hs (by linarith)
  · by_cases ha : InBand a γ
    · rw [← hx,← hy]
      apply (ht a ha).trans
      apply (trial_cost b hk he h a ha).1.trans
      exact mul_le_mul_of_nonneg_left (by linarith) hp.le
    · have hout := escape a b.c ha
      rw [hx,hy] at hout
      exact hout.elim (pole _ hn) (pole _ hs)

theorem D_from_trial (hk : 1 < b.k) (hγ : 0 < γ) (he : 0 < ε)
    (h : Fits b.c b.k b.scale b.T γ ε) (x y : Double E π)
    (ht : ∀ δ : ℝ, 0 < δ →
      let d := dist ((correspondence g b).symm x) ((correspondence g b).symm y)
      north x y / b.k ≤ d + δ + 2*γ ∨ south x y / b.k ≤ d + δ + 2*γ ∨
        ∃ a : Arc E, InBand a γ ∧ atAngle a 0 = x ∧ atAngle a 1 = y ∧ trial b a ≤ d + δ) :
    D b.c x y ≤ (1 + ε) *
      (dist ((correspondence g b).symm x) ((correspondence g b).symm y) + 2*γ) := by
  have hp : 0 < 1 + ε := by positivity
  apply approx_cost hp
  intro δ hδ
  let d := dist ((correspondence g b).symm x) ((correspondence g b).symm y)
  have pole (r : ℝ) (hr : D b.c x y ≤ r) (hc : r / b.k ≤ d + δ + 2*γ) :
      D b.c x y ≤ (1+ε)*(d + δ + 2*γ) := by
    apply hr.trans
    apply ((div_le_iff₀ b.hk).mp hc).trans
    rw [mul_comm (1+ε)]
    have hd : 0 ≤ d := dist_nonneg
    exact mul_le_mul_of_nonneg_left h.1 (by positivity)
  rcases ht δ hδ with hn | hs | ⟨a,ha,hx,hy,htrial⟩
  · exact pole _ (le_north b.c x y) hn
  · exact pole _ (le_south b.c x y) hs
  · have hcost := le_cost b.c a
    rw [hx,hy] at hcost
    apply hcost.trans
    apply (trial_cost b hk he h a ha).2.trans
    exact mul_le_mul_of_nonneg_left (htrial.trans (by linarith)) hp.le

#print axioms distance_from_arcs
#print axioms D_from_trial
end Diameter.Suspension
