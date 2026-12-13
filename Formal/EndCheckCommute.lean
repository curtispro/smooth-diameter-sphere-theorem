import Formal.EndCheckNumerator
import Formal.Cometric

/-!
# Pullback of an ambient product quotient through a frame

Suppose J pulls the Euclidean scalar product back to the base metric B,
and intertwines the infinitesimal orbit maps on the chart and ambient
space. Then the pullback of the inverse ambient cometric is exactly the
inverse of the chart cometric. No surjectivity of J is used.
-/
set_option maxHeartbeats 750000
noncomputable section
open Real Set Filter Topology
open scoped ContDiff RealInnerProductSpace InnerProduct
namespace Diameter.EndCheck
variable {E V H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace E] [CompleteSpace V] [CompleteSpace H]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ H]
    {f : ℝ → ℝ} {μ : E → ℝ} {z : E} {r : ℝ}
    {J : E →L[ℝ] H} {K : V →L[ℝ] H} {L : Action E V}

theorem commute (hp : Positive (op f z)) (hr : 0 < r) (hm : μ z = (r^2)⁻¹)
    (hj : ∀ X Y : E, ⟪J X,J Y⟫ = cart f z X Y) (hk : ∀ q, J (((L z)†) q) = K q)
    (X Y : E) :
    ⟪Cometric.metric K 0 r (J X),J Y⟫ = Stage.quotientForm f μ L z X Y := by
  have ha (U : E) : (K†) (J ((op f z).inverse U)) = L z U := by
    apply ext_inner_right ℝ
    intro q
    rw [ContinuousLinearMap.adjoint_inner_left,← hk,hj,← op_inner,undo hp.inv,
      ContinuousLinearMap.adjoint_inner_right]
  have hb (U : E) :
      Cometric.coMetric K 0 r (J ((op f z).inverse U)) = J (co f μ L z U) := by
    simp only [Cometric.product_cometric,co,ContinuousLinearMap.add_apply,
      ContinuousLinearMap.id_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,
      ha,map_add,map_smul,hk,hm]
  have hc : Cometric.metric K 0 r (J X) = J ((op f z).inverse (met f μ L z X)) := by
    apply (Cometric.coMetric_invertible K 0 hr).inverse_apply_eq.mpr
    have hμ : 0 ≤ μ z := by rw [hm]; positivity
    rw [hb,met,undo (co_positive L hp hμ).inv]
  rw [hc,hj,← op_inner,undo hp.inv]
  rfl

#print axioms commute
end Diameter.EndCheck
