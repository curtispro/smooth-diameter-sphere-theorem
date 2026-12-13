import Formal.TwistTotal
import Formal.TwistCollar
import Formal.SouthCheckCap
import Formal.SouthCheckMetric

/-! The connection metric of the southern moving-frame calculation is
exactly the germ of the total metric in the indicated product chart.
The formula includes the edge of the compression support. -/
noncomputable section
open Real Filter Topology Set
open scoped RealInnerProductSpace ContDiff Quaternion
namespace Diameter.TwistCap
open TwistMetric TwistMark TwistNorth Stereo DoubleWarp
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {L ε A u : ℝ} {f w : ℝ → ℝ} {y : E → Space}

theorem chart_height (s : SouthCheck.Params E) (hs : s ∈ SouthCheck.values)
    (hz : ∀ p, embed (y p) = SouthCheck.normal s p)
    (hg : ∀ U, ⟪s.2.2.2,U⟫ = - (s.2.2.1 U).2.re) (p : E) :
    SouthCheck.Round.height (SouthCheck.capData a_pos s hs) p = -⟪y p,N⟫ := by
  change √(heightSq 1 p) * (-s.2.1.2.re) + ⟪s.2.2.2,p⟫ = _
  rw [TwistNorth.axis,hz,hg,SouthCheck.normal]
  simp only [heightSq,one_pow,Prod.snd_add,Quaternion.re_add]
  change √(1 - ⟪p,p⟫) * (-s.2.1.2.re) + - (s.2.2.1 p).2.re =
    -(√(1 - ⟪p,p⟫) * s.2.1.2.re + (s.2.2.1 p).2.re)
  ring

theorem speed (s : SouthCheck.Params E) (hu : s.1 = u)
    (hz : ∀ p, embed (y p) = SouthCheck.normal s p)
    (v : E × Lie → ℍ) (q : E × Lie)
    (hy : DifferentiableAt ℝ y q.1) (hn : ‖y q.1‖ = 1) (U : E × Lie) :
    Base.shifted u (y ∘ Prod.fst) v q U =
      SouthCheck.Lift.speed (SouthCheck.potential a s) q.1 (v q) (U.1,fderiv ℝ v q U) := by
  have hd : fderiv ℝ (SouthCheck.normal s) q.1 U.1 =
      embed (fderiv ℝ y q.1 U.1) := by
    rw [show SouthCheck.normal s = embed ∘ y from (funext hz).symm]
    exact DFunLike.congr_fun (embed.hasFDerivAt.comp q.1 hy.hasFDerivAt).fderiv _
  have hf : fderiv ℝ (y ∘ Prod.fst) q U = fderiv ℝ y q.1 U.1 :=
    DFunLike.congr_fun (hy.hasFDerivAt.comp q hasFDerivAt_fst).fderiv _
  have he : SouthCheck.potential a s q.1 U.1 = u • potential (y q.1) (fderiv ℝ y q.1 U.1) := by
    change s.1 • SouthCheck.project (Differential.A a 1 (SouthCheck.normal s q.1)
      (fderiv ℝ (SouthCheck.normal s) q.1 U.1)) = _
    rw [hu,hd,← hz]
    rfl
  change (u • Differential.A a 1 (embed (y q.1)) (embed (fderiv ℝ (y ∘ Prod.fst) q U))) * v q +
    fderiv ℝ v q U =
    fderiv ℝ v q U + (SouthCheck.potential a s q.1 U.1).val * v q
  rw [hf,he,Submodule.coe_smul_of_tower,pot_val hn,add_comm]

theorem coefficients (G : Splice.Good L ε A f w) (he : 0 < ε)
    (s : SouthCheck.Params E) (hs : s ∈ SouthCheck.values) (hu : s.1 = u)
    (hc : Compression.height (embed (y 0)) ≤ a)
    (hy : ∀ᶠ p in 𝓝 0, ContDiffAt ℝ ∞ y p ∧ ‖y p‖ = 1 ∧
      ∀ U W, ⟪fderiv ℝ y p U,fderiv ℝ y p W⟫ = roundPair 1 p U W)
    (hz : ∀ p, embed (y p) = SouthCheck.normal s p)
    (hg : ∀ U, ⟪s.2.2.2,U⟫ = - (s.2.2.1 U).2.re)
    (v : E × Lie → ℍ) :
    ∀ᶠ q in 𝓝 (0 : E × Lie), ∀ U W, (base G he).total u (y ∘ Prod.fst) v q U W =
      SouthCheck.Lift.metric (SouthCheck.potential a s)
        (SouthCheck.Round.radius (SouthCheck.capData a_pos s hs) ε A)
        q.1 (v q) (U.1, fderiv ℝ v q U) (W.1, fderiv ℝ v q W) := by
  have h₁ : Tendsto (@Prod.fst E Lie) (𝓝 0) (𝓝 0) := continuousAt_fst
  have hc' := hy.self_of_nhds.1.continuousAt.eventually (cap_collar G he hc)
  filter_upwards [h₁.eventually hy,h₁.eventually hc'] with q hq hcov
  intro U W
  obtain ⟨hW,hr⟩ := hcov hq.2.1
  have hd := hq.1.differentiableAt (by simp)
  have hf (X : E × Lie) : fderiv ℝ (y ∘ Prod.fst) q X = fderiv ℝ y q.1 X.1 :=
    DFunLike.congr_fun (hd.hasFDerivAt.comp q hasFDerivAt_fst).fderiv _
  rw [Base.total_apply,speed s hu hz v q hd hq.2.1,speed s hu hz v q hd hq.2.1,hf,hf]
  simp only [Function.comp_apply,hW,hr,ContinuousLinearMap.id_apply,hq.2.2,
    SouthCheck.Lift.metric,SouthCheck.Round.radius,chart_height s hs hz hg]

#print axioms coefficients
end Diameter.TwistCap
