import Formal.QuotCheckCurved

/-!
# A six-dimensional quotient chart chosen without reference to curvature

Use the graph of a hemisphere in its tangent hyperplane. Projection back
to the hyperplane is linear on the ambient space. It gives both a smooth
coordinate for the quotient map and pointwise injectivity of the graph
derivative everywhere near the chart centre.
-/
noncomputable section
open Filter Topology Module
open scoped RealInnerProductSpace ContDiff
namespace Diameter.QuotCheck
open CoveredPath (sphere sphere_zero sphere_unit)
variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private theorem chart_eq (x : E) (hx : ‖x‖ = 1) (i : V →L[ℝ] E) (P : E →L[ℝ] V)
    (hp : P x = 0) (hP : ∀ W, ⟪x,W⟫ = 0 → i (P W) = W)
    {z : E} (hz : ‖z‖ = 1) (ho : 0 < ⟪x,z⟫) :
    sphere x i (P z) = z := by
  have hy : ⟪x,x⟫ = 1 := by rw [real_inner_self_eq_norm_sq,hx,one_pow]
  have ht := hP (z - ⟪x,z⟫ • x) (by
    rw [inner_sub_right, real_inner_smul_right, hy, mul_one,sub_self])
  rw [map_sub,map_smul,hp,smul_zero,sub_zero] at ht
  have hh : 1 - ⟪i (P z),i (P z)⟫ = ⟪x,z⟫^2 := by
    rw [ht]
    simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
      real_inner_comm z x,hy,real_inner_self_eq_norm_sq z,hz]
    ring
  rw [sphere, hh, Real.sqrt_sq ho.le, ht]
  exact add_sub_cancel _ _

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]

private theorem frame (y : E) (hy : ‖y‖ = 1) (hd : finrank ℝ E = finrank ℝ V + 1) :
    ∃ (i : V →L[ℝ] E) (P : E →L[ℝ] V), (∀ X, ⟪y,i X⟫ = 0) ∧
      (∀ v, P (i v) = v) ∧ P y = 0 ∧ ∀ W, ⟪y,W⟫ = 0 → i (P W) = W := by
  have hyy : ⟪y,y⟫ = 1 := by rw [real_inner_self_eq_norm_sq,hy,one_pow]
  let l : E →ₗ[ℝ] ℝ := (innerSL ℝ y).toLinearMap
  have ly : l y = 1 := hyy
  let J := LinearMap.ker l
  have hdim : finrank ℝ V = finrank ℝ J := by
    have hs : Function.Surjective l := fun a => ⟨a • y,by rw [map_smul,ly,smul_eq_mul,mul_one]⟩
    have he := LinearMap.finrank_range_add_finrank_ker l
    rw [LinearMap.range_eq_top.mpr hs,finrank_top,finrank_self,hd] at he
    rw [add_comm] at he
    exact (Nat.add_right_cancel he).symm
  have tj (x : J) : ⟪y,(x:E)⟫ = 0 := x.property
  let e := LinearEquiv.ofFinrankEq V J hdim
  let i := LinearMap.toContinuousLinearMap (J.subtype.comp e.toLinearMap)
  let P : E →ₗ[ℝ] E := LinearMap.id - l.smulRight y
  have eq (W : E) : P W = W - l W • y := rfl
  let Q := P.codRestrict J (fun W => by
    change l (P W) = 0
    rw [eq,map_sub,map_smul,ly,smul_eq_mul,mul_one,sub_self])
  let proj := LinearMap.toContinuousLinearMap (e.symm.toLinearMap.comp Q)
  refine ⟨i,proj,fun X => tj (e X),?_,?_,?_⟩
  · intro v
    change e.symm (Q (e v)) = v
    have hq : Q (e v) = e v := by
      apply Subtype.ext
      change P (e v) = e v
      rw [eq,show l (e v) = 0 from (e v).property, zero_smul,sub_zero]
    rw [hq,e.symm_apply_apply]
  · change e.symm (Q y) = 0
    have hq : Q y = 0 := by
      apply Subtype.ext
      change P y = 0
      rw [eq,ly,one_smul,sub_self]
    rw [hq,map_zero]
  · intro W hw
    change (e (e.symm (Q W)) : E) = W
    rw [e.apply_symm_apply]
    change P W = W
    rw [eq,show l W = 0 from hw,zero_smul,sub_zero]

theorem target_chart (y : E) (hy : ‖y‖ = 1) (hd : finrank ℝ E = finrank ℝ V + 1) :
    ∃ (ψ : V → E) (R : E →L[ℝ] V), ψ 0 = y ∧ R y = 0 ∧
      (∀ᶠ q in 𝓝 (0:V), ContDiffAt ℝ ∞ ψ q) ∧
      (∀ᶠ q in 𝓝 (0:V), ‖ψ q‖ = 1) ∧
      (∀ᶠ q in 𝓝 (0:V), Function.Injective (fderiv ℝ ψ q)) ∧
      (∀ᶠ z in 𝓝 y, ‖z‖ = 1 → ψ (R z) = z) := by
  obtain ⟨i,R,hi,hL,h₀,hR⟩ := frame y hy hd
  have hs : ∀ᶠ q in 𝓝 (0:V), ContDiffAt ℝ ∞ (sphere y i) q := by
    have hc : Continuous (fun v => ⟪i v,i v⟫) := i.continuous.inner i.continuous
    filter_upwards [hc.continuousAt.eventually (gt_mem_nhds (by simp : ⟪i 0,i 0⟫ < 1))] with v hv
    have hd : ContDiffAt ℝ ∞ i v := i.contDiff.contDiffAt
    exact (((contDiffAt_const.sub (hd.inner ℝ hd)).sqrt (sub_pos.mpr hv).ne').smul
      contDiffAt_const).add hd
  refine ⟨sphere y i,R,sphere_zero _ _,h₀,hs,sphere_unit hy i hi,?_,?_⟩
  · have h : R ∘ sphere y i = id := by
      funext v
      simp [sphere,h₀,hL]
    filter_upwards [hs] with q hq
    have he := congrArg (fun f => fderiv ℝ f q) h
    dsimp only at he
    rw [fderiv_comp q (R.differentiableAt) (hq.differentiableAt (by simp)),fderiv_id] at he
    intro X Y e
    have hv := DFunLike.congr_fun he X
    rw [ContinuousLinearMap.comp_apply,e] at hv
    exact hv.symm.trans (DFunLike.congr_fun he Y)
  · have hc : Continuous (fun z => ⟪y,z⟫) := continuous_const.inner continuous_id
    have hh : 0 < ⟪y,y⟫ := by rw [real_inner_self_eq_norm_sq,hy]; norm_num
    filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hh)] with z hz hn
    exact chart_eq y hy i R h₀ hR hn hz

#print axioms target_chart
end Diameter.QuotCheck
