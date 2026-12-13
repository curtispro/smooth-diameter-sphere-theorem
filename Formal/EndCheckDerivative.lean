import Formal.EndCheckAngles

/-!
# Differential of a polar parametrization in the fixed ambient space

The radial and angular parameters may depend on the same variables.
The tangent constraints follow by differentiation of the unit and
orthogonality conditions on a neighborhood.
-/
noncomputable section
open Real Filter Topology Set
open scoped ContDiff RealInnerProductSpace
namespace Diameter.Stereo.Interior
open TwistMark TwistNorth DirectReturn
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2200000

variable {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
  {r : T → ℝ} {z : T → Space} {p : T}

lemma dY (L : ℝ) (hr : DifferentiableAt ℝ r p) (hz : DifferentiableAt ℝ z p) (X : T) :
    fderiv ℝ (fun q => point (Marking.marking L (r q)) (z q)) p X =
      (deriv (Marking.marking L) (r p) * fderiv ℝ r p X) • direction (Marking.marking L (r p)) (z p)
      + sin (Marking.marking L (r p)) • fderiv ℝ z p X := by
  have hc := ((Marking.marking_smooth L).differentiable (by simp) (r p)).hasDerivAt
  have hd := hc.comp_hasFDerivAt p hr.hasFDerivAt
  have he := (hd.cos.fun_neg.smul_const N).fun_add (hd.sin.fun_smul hz.hasFDerivAt)
  simp only [Function.comp_apply] at he
  unfold point
  rw [he.fderiv]
  simp only [ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.neg_apply,smul_eq_mul,
    direction]
  module

lemma dN (hz : DifferentiableAt ℝ z p) (hN : ∀ᶠ q in 𝓝 p, ⟪N,z q⟫ = 0) (X : T) :
    ⟪N,fderiv ℝ z p X⟫ = 0 := by
  have he : (fun q => ⟪N,z q⟫) =ᶠ[𝓝 p] (fun _ => (0:ℝ)) := hN
  have eq := DFunLike.congr_fun (he.fderiv_eq (𝕜 := ℝ)) X
  rw [fderiv_inner_apply ℝ (differentiableAt_const N) hz] at eq
  simpa only [fderiv_const_apply,ContinuousLinearMap.zero_apply,inner_zero_left,add_zero] using eq

lemma dZ (hz : DifferentiableAt ℝ z p) (hZ : ∀ᶠ q in 𝓝 p, ‖z q‖ = 1) (X : T) :
    ⟪z p,fderiv ℝ z p X⟫ = 0 := by
  have he : (fun q => ⟪z q,z q⟫) =ᶠ[𝓝 p] (fun _ => (1:ℝ)) := by
    filter_upwards [hZ] with q hq
    rw [real_inner_self_eq_norm_sq,hq,one_pow]
  have eq := DFunLike.congr_fun (he.fderiv_eq (𝕜 := ℝ)) X
  rw [fderiv_inner_apply ℝ hz hz,real_inner_comm (z p) (fderiv ℝ z p X)] at eq
  simp only [fderiv_const_apply,ContinuousLinearMap.zero_apply] at eq
  linarith

#print axioms dY
#print axioms dN
#print axioms dZ
end Diameter.Stereo.Interior
