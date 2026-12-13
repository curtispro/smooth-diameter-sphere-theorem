import Formal.AngularScaled
import Formal.RoundCheck
import Formal.TwistNorth
import Formal.TwistSubmersion

/-!
# Orbit fields in scaled angular coordinates

The infinitesimal conjugation field is tangent to the equatorial sphere.
Its norm is bounded by twice the generator norm. The derivative of any
normalized angular chart therefore gives the same bound in the model space.
-/
noncomputable section
open Real Filter Topology Set Module
open scoped RealInnerProductSpace ContDiff Quaternion
namespace Diameter.AngularPolar
open DoubleWarp TwistMark TwistNorth TwistMetric
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 1800000
set_option maxRecDepth 4000

variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] {R : ℝ}

theorem vertical_axis (Z : Space) (q : Lie) : ⟪N,infinitesimal Z q⟫ = 0 := by
  rw [real_inner_comm _ N,axis,emb_inf,Differential.K_apply]
  simp
  ring

theorem bracket_bound (q x : ℍ) : ‖q*x - x*q‖^2 ≤ (2*‖q‖)^2 * ‖x‖^2 := by
  have h : ‖q*x - x*q‖ ≤ (2*‖q‖) * ‖x‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul,norm_mul]
    exact le_of_eq (by ring)
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

theorem orbit_bound {Z : Space} (hz : ‖Z‖ = 1) (q : Lie) :
    ‖infinitesimal Z q‖ ≤ 2 * ‖q‖ := by
  have h : ‖infinitesimal Z q‖ ^2 ≤ (2*‖q‖)^2 := by
    rw [← TwistMark.length,emb_inf,Differential.K_apply]
    have hq := add_le_add (bracket_bound q.val (embed Z).1) (bracket_bound q.val (embed Z).2)
    rw [← mul_add,← Compression.energy,TwistMark.length,hz,one_pow,mul_one] at hq
    exact hq
  nlinarith only [h,show 0 ≤ 2 * ‖q‖ by positivity]

theorem perpendicular {e : V → E} {N : E}
    (hd : DifferentiableAt ℝ e 0) (ho : ∀ᶠ v in 𝓝 0, ⟪N,e v⟫ = 0) (U : V) :
    ⟪N,fderiv ℝ e 0 U⟫ = 0 := by
  have h : (fun v => ⟪N,e v⟫) =ᶠ[𝓝 0] (fun _ => (0:ℝ)) := ho
  have he := congrArg (fun L : V →L[ℝ] ℝ => L U) h.fderiv_eq
  rw [((hasFDerivAt_const N (0:V) (𝕜 := ℝ)).inner ℝ hd.hasFDerivAt).fderiv,
    fderiv_const_apply] at he
  simpa only [ContinuousLinearMap.comp_apply,fderivInnerCLM_apply,
    ContinuousLinearMap.prod_apply,ContinuousLinearMap.zero_apply,inner_zero_left,add_zero] using he

theorem scaled_lift [FiniteDimensional ℝ V] {Z : Space} {e : V → Space}
    (hZ : ‖Z‖ = 1) (hN : ⟪N,Z⟫ = 0)
    (hd : finrank ℝ Space = finrank ℝ V + 2) (hr : 0 < R) (h₀ : e 0 = Z)
    (he : ∀ᶠ v in 𝓝 0, ContDiffAt ℝ ∞ e v ∧ ‖e v‖ = 1 ∧ ⟪N,e v⟫ = 0 ∧
      ∀ U W : V, ⟪fderiv ℝ e v U,fderiv ℝ e v W⟫ = (1/R^2)*roundPair R v U W) :
    ∃ K : Lie →L[ℝ] V, (∀ q, ‖K q‖ ≤ 2 * ‖q‖) ∧
      ∀ q, fderiv ℝ e 0 (R • K q) = infinitesimal Z q := by
  let l := (innerSL ℝ N).toLinearMap.prod (innerSL ℝ Z).toLinearMap
  let J := LinearMap.ker l
  have hs : Function.Surjective l := by
    intro a
    refine ⟨a.1 • N + a.2 • Z,?_⟩
    change (⟪N,a.1 • N + a.2 • Z⟫,⟪Z,a.1 • N + a.2 • Z⟫) = a
    simp only [one_pow,mul_one,mul_zero,add_zero,zero_add,Prod.mk.eta,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,TwistNorth.unit,hZ,hN,
      show ⟪Z,N⟫ = 0 from (real_inner_comm N Z).trans hN]
  have hdim : finrank ℝ V = finrank ℝ J := by
    have h := LinearMap.finrank_range_add_finrank_ker l
    rw [LinearMap.range_eq_top.mpr hs,finrank_top,finrank_prod,finrank_self,hd] at h
    change finrank ℝ V = finrank ℝ (LinearMap.ker l)
    omega
  let D := R • (fderiv ℝ e 0).toLinearMap
  have hp := he.self_of_nhds.1.differentiableAt (by simp)
  have ht (U : V) : D U ∈ J := by
    have ht₁ := perpendicular hp (he.mono fun _ hh => hh.2.2.1) U
    have ht₂ := RoundCheck.tangent hp (he.mono fun _ hh => hh.2.1) U
    rw [h₀] at ht₂
    change (⟪N,R • fderiv ℝ e 0 U⟫,⟪Z,R • fderiv ℝ e 0 U⟫) = (0,0)
    simp only [real_inner_smul_right,ht₁,ht₂,mul_zero]
  have hi (U : V) : ‖D U‖ = ‖U‖ := by
    have h : ‖D U‖^2 = ‖U‖^2 := by
      rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq]
      change ⟪R • fderiv ℝ e 0 U,R • fderiv ℝ e 0 U⟫ = _
      rw [real_inner_smul_left,real_inner_smul_right,he.self_of_nhds.2.2.2,round_center]
      field_simp
    nlinarith only [h,norm_nonneg (D U),norm_nonneg U]
  let T := D.codRestrict J ht
  have hinj : Function.Injective T := by
    intro U W h
    have hh : D U = D W := congrArg Subtype.val h
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    rw [← hi,map_sub,hh,sub_self,norm_zero]
  let e' := LinearEquiv.ofBijective T
    ⟨hinj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩
  let I := (infinitesimal Z).toLinearMap.codRestrict J
    (fun q => show l (infinitesimal Z q) = 0 from Prod.ext (vertical_axis _ _) (inf_tangent _ _))
  let K := LinearMap.toContinuousLinearMap (e'.symm.toLinearMap.comp I)
  have hK (q : Lie) : D (K q) = infinitesimal Z q :=
    congrArg Subtype.val (e'.apply_symm_apply (I q))
  refine ⟨K,?_,?_⟩
  · intro q
    rw [← hi,hK]
    exact orbit_bound hZ q
  · intro q
    rw [map_smul]
    exact hK q

#print axioms orbit_bound
#print axioms scaled_lift
end Diameter.AngularPolar
