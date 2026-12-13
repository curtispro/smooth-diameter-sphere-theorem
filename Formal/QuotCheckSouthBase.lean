import Formal.QuotCheckBuild
import Formal.AngularScaled
import Formal.SouthCheckGauge

/-!
# Instantiating the gauge parameters on the supported cap

Choose a linear isometry onto the tangent space at a marked point.
The product norm on the ambient pair is at most its Euclidean norm.
The derivative of the negative height is represented by the adjoint
applied to the negative north axis and has norm at most one.
-/
noncomputable section
open Filter Topology Module Real Set
open scoped RealInnerProductSpace ContDiff Quaternion
namespace Diameter.QuotCheck
open TwistMark TwistMetric TwistNorth AngularPolar
open DoubleWarp (roundPair)
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 5000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {X : Space} {u : ℝ}

private theorem ambient_norm (X : Space) : ‖embed X‖ ≤ ‖X‖ := by
  have h := TwistMark.length X
  unfold Compression.energy at h
  rw [Prod.norm_def]
  exact max_le (by nlinarith [sq_nonneg ‖(embed X).2‖,norm_nonneg X])
    (by nlinarith [sq_nonneg ‖(embed X).1‖,norm_nonneg X])

private theorem in_cap (hX : ‖X‖ = 1) (hc : Compression.height (embed X) ≤ a) :
    embed X ∈ SouthCheck.cap := by
  have ht := abs_real_inner_le_norm X N
  rw [hX,TwistNorth.unit,one_mul,axis] at ht
  refine ⟨TwistMark.unit hX,?_,by linarith [(abs_le.mp ht).1]⟩
  have hz : (1:ℝ)/2 ≤ cos (π/6) := by
    rw [← cos_pi_div_three]
    apply cos_le_cos_of_nonneg_of_le_pi <;> linarith [Real.pi_pos]
  change 1 + (embed X).2.re ≤ 1 - cos (π/6) at hc
  linarith

private theorem basis (hX : ‖X‖ = 1) (hd : finrank ℝ E = 6) :
    ∃ i : E →L[ℝ] Space, (∀ U, ⟪X,i U⟫ = 0) ∧ (∀ U W, ⟪i U,i W⟫ = ⟪U,W⟫) ∧
      ∀ U, ‖i U‖ = ‖U‖ := by
  let l := (innerSL ℝ X).toLinearMap
  let J := LinearMap.ker l
  have ly : l X = 1 := by change ⟪X,X⟫ = 1; rw [real_inner_self_eq_norm_sq,hX,one_pow]
  have hs : Function.Surjective l := fun a => ⟨a • X,by rw [map_smul,ly,smul_eq_mul,mul_one]⟩
  have hdim : finrank ℝ E = finrank ℝ J := by
    have h := LinearMap.finrank_range_add_finrank_ker l
    rw [LinearMap.range_eq_top.mpr hs,finrank_top,finrank_self,real_dimension] at h
    change finrank ℝ E = finrank ℝ (LinearMap.ker l)
    omega
  let e := (stdOrthonormalBasis ℝ E).equiv (stdOrthonormalBasis ℝ J) (finCongr hdim)
  let i := LinearMap.toContinuousLinearMap (J.subtype.comp e.toLinearEquiv.toLinearMap)
  exact ⟨i,fun U => (e U).property,e.inner_map_map,e.norm_map⟩

theorem south_base (hX : ‖X‖ = 1) (hc : Compression.height (embed X) ≤ a)
    (hu : u ∈ Icc (0:ℝ) 1) (hd : finrank ℝ E = 6) :
    ∃ (s : SouthCheck.Params E) (y : E → Space), s ∈ SouthCheck.values ∧ s.1 = u ∧ y 0 = X ∧
      (∀ᶠ p in 𝓝 0, ContDiffAt ℝ ∞ y p ∧ ‖y p‖ = 1 ∧ ∀ U W,
        ⟪fderiv ℝ y p U,fderiv ℝ y p W⟫ = roundPair 1 p U W) ∧
      (∀ p, embed (y p) = SouthCheck.normal s p) ∧
      (∀ U, ⟪s.2.2.2,U⟫ = -(s.2.2.1 U).2.re) := by
  obtain ⟨i,hi,hj,hk⟩ := basis hX hd
  let D := embed.comp i
  let w := ContinuousLinearMap.adjoint i (-N)
  have gw (U : E) : ⟪w,U⟫ = -(D U).2.re := by
    rw [show w = _ from rfl,ContinuousLinearMap.adjoint_inner_left,inner_neg_left,
      real_inner_comm (i U) N,axis]
    rfl
  have gwn : ‖w‖ ≤ 1 := by
    have ht := abs_real_inner_le_norm (i w) N
    rw [hk,TwistNorth.unit,mul_one,axis] at ht
    have he := gw w
    rw [real_inner_self_eq_norm_sq] at he
    change ‖w‖^2 = -(embed (i w)).2.re at he
    nlinarith only [(neg_le_abs (embed (i w)).2.re).trans ht,he]
  have hD : ‖D‖ ≤ 1 := by
    apply D.opNorm_le_bound zero_le_one
    intro U
    rw [one_mul,← hk U]
    exact ambient_norm (i U)
  obtain ⟨h₀,hy,_⟩ := scaled X i hX hi hj (show 0 < (1:ℝ) from zero_lt_one)
  refine ⟨(u,embed X,D,w),sphereR 1 X i,
    ⟨hu,in_cap hX hc,?_,?_⟩,
    rfl,h₀,?_,?_,gw⟩
  · exact (dist_zero_right D).trans_le hD
  · rw [mem_closedBall_zero_iff]; exact gwn
  · filter_upwards [hy] with q hq
    exact ⟨hq.1,hq.2.1,fun U W => by simpa using hq.2.2 U W⟩
  · intro p
    change embed ((1:ℝ)⁻¹ • (√((1:ℝ)^2-⟪p,p⟫) • X + i p)) =
      √(1-⟪p,p⟫) • embed X + embed (i p)
    simp

#print axioms south_base
end Diameter.QuotCheck
