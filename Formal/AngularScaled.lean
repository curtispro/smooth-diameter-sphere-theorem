import Formal.AngularPolar
import Formal.DoubleWarp
import Formal.TwistMetric

/-! # Fixed-scale charts on the equator and the unit quaternion group -/
noncomputable section
open Real Filter Topology Set Module
open scoped RealInnerProductSpace ContDiff Quaternion
namespace Diameter.AngularPolar
open DoubleWarp
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] {R : ℝ}

def insert (Z : E) (i : V →L[ℝ] E) : (ℝ × V) →L[ℝ] E :=
  (ContinuousLinearMap.fst ℝ ℝ V).smulRight Z + i.comp (ContinuousLinearMap.snd ℝ ℝ V)

def sphereR (R : ℝ) (Z : E) (i : V →L[ℝ] E) (v : V) := R⁻¹ • insert Z i (chart R v)

theorem scaled (Z : E) (i : V →L[ℝ] E) (hz : ‖Z‖ = 1) (ht : ∀ v, ⟪Z,i v⟫ = 0)
    (hi : ∀ v w, ⟪i v,i w⟫ = ⟪v,w⟫) (hr : 0 < R) :
    sphereR R Z i 0 = Z ∧
    (∀ᶠ v in 𝓝 0, ContDiffAt ℝ ∞ (sphereR R Z i) v ∧ ‖sphereR R Z i v‖ = 1 ∧
      ∀ U W, ⟪fderiv ℝ (sphereR R Z i) v U,fderiv ℝ (sphereR R Z i) v W⟫ =
        (1/R^2) * roundPair R v U W) ∧
      ∀ U, fderiv ℝ (sphereR R Z i) 0 U = R⁻¹ • i U := by
  have hp : 0 < heightSq R (0:V) := by simp [heightSq,hr]
  have hs (v : V) (hv : 0 < heightSq R v) : ContDiffAt ℝ ∞ (sphereR R Z i) v := by
    have hc : ContDiffAt ℝ ∞ (chart R) v :=
      ((contDiffAt_const.sub (contDiffAt_id.inner ℝ contDiffAt_id)).sqrt hv.ne').prodMk contDiffAt_id
    exact contDiffAt_const.smul ((insert Z i).contDiff.contDiffAt.comp v hc)
  have hd (v : V) (hv : 0 < heightSq R v) (U : V) :
      fderiv ℝ (sphereR R Z i) v U = R⁻¹ • insert Z i (dChart R v U) := by
    have a := ((hs v hv).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
      0 (line_deriv v U) (by simp)
    have bb := ((insert Z i).hasFDerivAt.comp_hasDerivAt 0 (chart_deriv hv U)).const_smul R⁻¹
    exact a.unique bb
  have hj (v w : ℝ × V) : ⟪insert Z i v,insert Z i w⟫ = v.1*w.1 + ⟪v.2,w.2⟫ := by
    change ⟪v.1 • Z + i v.2,w.1 • Z + i w.2⟫ = _
    simp [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
      real_inner_self_eq_norm_sq Z,hz,ht,hi,show ⟪i v.2,Z⟫ = 0 from (real_inner_comm Z _).trans (ht _)]
    exact mul_comm _ _
  refine ⟨?_,?_,?_⟩
  · change R⁻¹ • (√(R^2 - ⟪(0:V),0⟫) • Z + i 0) = Z
    simp [Real.sqrt_sq hr.le,inv_smul_smul₀ hr.ne']
  · have hc : Continuous (heightSq R : V → ℝ) := continuous_const.sub (continuous_id.inner continuous_id)
    filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hp)] with v hv
    refine ⟨hs v hv,?_,?_⟩
    · have he : ‖insert Z i (chart R v)‖ ^ 2 = R ^ 2 := by
        rw [← real_inner_self_eq_norm_sq,hj,← sq,real_inner_self_eq_norm_sq]
        exact chart_mem hv
      have he' : ‖insert Z i (chart R v)‖ = R := by
        nlinarith only [he,hr,norm_nonneg (insert Z i (chart R v))]
      rw [sphereR,norm_smul,norm_inv,he',Real.norm_eq_abs,abs_of_pos hr,inv_mul_cancel₀ hr.ne']
    · intro U W
      rw [hd v hv, hd v hv,real_inner_smul_left,real_inner_smul_right,hj,chart_metric hv]
      ring
  · intro U
    rw [hd 0 hp]
    change R⁻¹ • ((-⟪(0:V),U⟫ / √(heightSq R (0:V))) • Z + i U) = _
    simp

theorem scaled_chart [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]
    (N Z : E) (hn : ‖N‖ = 1) (hz : ‖Z‖ = 1)
    (h : ⟪N,Z⟫ = 0) (hd : finrank ℝ E = finrank ℝ V + 2) (hr : 0 < R) :
    ∃ z : V → E, z 0 = Z ∧ ∀ᶠ v in 𝓝 0, ContDiffAt ℝ ∞ z v ∧ ‖z v‖ = 1 ∧ ⟪N,z v⟫ = 0 ∧
      ∀ U W : V, ⟪fderiv ℝ z v U,fderiv ℝ z v W⟫ = (1/R^2) * roundPair R v U W := by
  obtain ⟨i,hi,hj,he⟩ := exists_frame N Z hn hz h hd
  obtain ⟨h₀,hs,_⟩ := scaled Z i hz hj he hr
  refine ⟨_,h₀,?_⟩
  filter_upwards [hs] with v hv
  refine ⟨hv.1,hv.2.1,?_,hv.2.2⟩
  change ⟪N,R⁻¹ • ((chart R v).1 • Z + i v)⟫ = 0
  simp [real_inner_smul_right,inner_add_right,hi,h]

theorem group_chart (hr : 0 < R) :
    ∃ e : TwistMetric.Lie → ℍ, e 0 = 1 ∧
    (∀ᶠ v in 𝓝 0, ContDiffAt ℝ ∞ e v ∧ ‖e v‖ = 1 ∧
      ∀ U W, ⟪fderiv ℝ e v U,fderiv ℝ e v W⟫ = (1/R^2) * roundPair R v U W) ∧
      ∀ U, fderiv ℝ e 0 U = R⁻¹ • U.val := by
  refine ⟨_,scaled 1 TwistMetric.Lie.subtypeL (by simp) ?_ (fun _ _ => rfl) hr⟩
  intro U
  change ⟪(1:ℍ),U.val⟫ = 0
  simpa [Quaternion.inner_def] using (show U.val.re = 0 from U.property)

#print axioms scaled_chart
#print axioms group_chart
end Diameter.AngularPolar
