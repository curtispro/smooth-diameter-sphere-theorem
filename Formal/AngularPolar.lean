import Formal.AngularFrame

/-!
# A spherical frame orthogonal to two fixed normals

At an arbitrary unit vector Z on the equatorial sphere perpendicular
to N, construct a smooth unit-valued parametrization with isometric
differential, and retain its ambient orthogonality.
-/

noncomputable section
open Real Filter Topology Set Module
open scoped RealInnerProductSpace ContDiff
namespace Diameter.AngularPolar
open CoveredPath
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]

theorem exists_frame (N Z : E) (hn : ‖N‖ = 1) (hz : ‖Z‖ = 1)
    (h : ⟪N,Z⟫ = 0) (hd : finrank ℝ E = finrank ℝ V + 2) :
    ∃ i : V →L[ℝ] E, (∀ U, ⟪N,i U⟫ = 0) ∧ (∀ U, ⟪Z,i U⟫ = 0) ∧
      ∀ U W : V, ⟪i U,i W⟫ = ⟪U,W⟫ := by
  let l := (innerSL ℝ N).toLinearMap.prod (innerSL ℝ Z).toLinearMap
  let J := LinearMap.ker l
  have hs : Function.Surjective l := by
    intro a
    refine ⟨a.1 • N + a.2 • Z,?_⟩
    change (⟪N,a.1 • N + a.2 • Z⟫,⟪Z,a.1 • N + a.2 • Z⟫) = a
    simp [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hn,hz,h,show ⟪Z,N⟫ = 0 from (real_inner_comm N Z).trans h]
  have hdim : finrank ℝ V = finrank ℝ J := by
    have he := LinearMap.finrank_range_add_finrank_ker l
    rw [LinearMap.range_eq_top.mpr hs,finrank_top,finrank_prod,finrank_self,hd] at he
    change finrank ℝ V = finrank ℝ (LinearMap.ker l)
    omega
  let e := (stdOrthonormalBasis ℝ V).equiv (stdOrthonormalBasis ℝ J) (finCongr hdim)
  let i := LinearMap.toContinuousLinearMap (J.subtype.comp e.toLinearEquiv.toLinearMap)
  refine ⟨i,?_,?_,e.inner_map_map⟩
  · exact fun U => congrArg Prod.fst (show l (e U) = 0 from (e U).property)
  · exact fun U => congrArg Prod.snd (show l (e U) = 0 from (e U).property)

theorem exists_chart (N Z : E) (hn : ‖N‖ = 1) (hz : ‖Z‖ = 1)
    (h : ⟪N,Z⟫ = 0) (hd : finrank ℝ E = finrank ℝ V + 2) :
    ∃ z : V → E, z 0 = Z ∧
      (∀ᶠ v in 𝓝 0, ContDiffAt ℝ ∞ z v ∧ ‖z v‖ = 1 ∧ ⟪N,z v⟫ = 0) ∧
      ∀ U W : V, ⟪fderiv ℝ z 0 U,fderiv ℝ z 0 W⟫ = ⟪U,W⟫ := by
  obtain ⟨i,hi,hj,he⟩ := exists_frame N Z hn hz h hd
  refine ⟨sphere Z i,sphere_zero _ _,?_,?_⟩
  · have hc : Continuous (fun v => ⟪i v,i v⟫) := i.continuous.inner i.continuous
    filter_upwards [sphere_unit hz i hj,
      hc.continuousAt.eventually (gt_mem_nhds (by simp : ⟪i 0,i 0⟫ < 1))] with v hv hq
    have hs : ContDiffAt ℝ ∞ i v := i.contDiff.contDiffAt
    refine ⟨(((contDiffAt_const.sub (hs.inner ℝ hs)).sqrt (sub_pos.mpr hq).ne').smul
      contDiffAt_const).add hs,hv,?_⟩
    simp [sphere,inner_add_right,real_inner_smul_right,h,hi]
  · rw [(sphere_deriv _ _).fderiv]
    exact he

#print axioms exists_frame
#print axioms exists_chart
end Diameter.AngularPolar
