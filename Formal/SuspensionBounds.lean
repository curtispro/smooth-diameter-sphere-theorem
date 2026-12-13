import Formal.SuspensionCost

/-!
# Basic properties of the suspension cost

The two pole routes give competitors even when there is no interior arc.
The real infimum is consequently finite and bounded below everywhere.
-/

noncomputable section
open Real Set Filter Topology
open scoped RealInnerProductSpace ContDiff
namespace Diameter.Suspension
open MarkedDouble BandLimit

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem costs_nonempty (c : ℝ) (x y : Double E π) : (costs c x y).Nonempty :=
  ⟨north x y,Or.inl rfl⟩

theorem costs_bddBelow (c : ℝ) (x y : Double E π) : BddBelow (costs c x y) := by
  refine ⟨0,?_⟩
  intro t ht
  rcases ht with h|h|⟨a,_,_,rfl⟩
  · rw [h]
    exact add_nonneg x.property.1.1 y.property.1.1
  · rw [h]
    exact add_nonneg (sub_nonneg.mpr x.property.1.2) (sub_nonneg.mpr y.property.1.2)
  · unfold cost Trace.length
    exact intervalIntegral.integral_nonneg zero_le_one fun _ _ => sqrt_nonneg _

theorem le_cost (c : ℝ) (a : Arc E) :
    D c (atAngle a 0) (atAngle a 1) ≤ cost c a :=
  csInf_le (costs_bddBelow _ _ _) (Or.inr (Or.inr ⟨a,rfl,rfl,rfl⟩))

theorem le_north (c : ℝ) (x y : Double E π) : D c x y ≤ north x y :=
  csInf_le (costs_bddBelow _ _ _) (Or.inl rfl)

theorem le_south (c : ℝ) (x y : Double E π) : D c x y ≤ south x y :=
  csInf_le (costs_bddBelow _ _ _) (Or.inr (Or.inl rfl))

#print axioms costs_bddBelow
end Diameter.Suspension
