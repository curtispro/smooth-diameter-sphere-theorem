import Formal.Differential
import Mathlib.Tactic.NoncommRing

/-! The vertical bracket on the actual imaginary quaternions. -/
open scoped RealInnerProductSpace Quaternion
noncomputable section
namespace Diameter.SouthCheck
open Differential ContinuousLinearMap
abbrev Vertical := ↥space

def project : ℍ →L[ℝ] Vertical :=
  imaginary.codRestrict space (fun q => by change q.im.re = 0; simp)

def C : Vertical →L[ℝ] Vertical →L[ℝ] Vertical :=
  (compL ℝ Vertical ℍ Vertical project).comp
    (((ContinuousLinearMap.mul ℝ ℍ) - (ContinuousLinearMap.mul ℝ ℍ).flip).bilinearComp
      space.subtypeL space.subtypeL)

theorem C_apply (x y : Vertical) : (C x y).val = x.val * y.val - y.val * x.val := by
  change (x.val * y.val - y.val * x.val).im = _
  apply Quaternion.ext <;> simp
  ring

theorem C_anti (x y : Vertical) : C x y = -C y x := by
  apply Subtype.ext
  change (C x y).val = -(C y x).val
  rw [C_apply,C_apply,neg_sub]

theorem C_jac (x y z : Vertical) : C (C x y) z + C (C y z) x + C (C z x) y = 0 := by
  apply Subtype.ext
  change (C (C x y) z).val + (C (C y z) x).val + (C (C z x) y).val = 0
  simp only [C_apply]
  noncomm_ring

theorem C_cyclic (x y z : Vertical) : ⟪C x y,z⟫ = ⟪C y z,x⟫ := by
  change ⟪(C x y).val,z.val⟫ = ⟪(C y z).val,x.val⟫
  rw [C_apply,C_apply,Quaternion.inner_def,Quaternion.inner_def]
  simp
  ring

theorem C_norm (x y : Vertical) :
    ‖C x y‖^2 = 4*((‖x‖*‖y‖)^2 - ⟪x,y⟫^2) := by
  have hx : x.val.re = 0 := x.property
  have hy : y.val.re = 0 := y.property
  change ‖(C x y).val‖^2 = 4*((‖x.val‖*‖y.val‖)^2 - ⟪x.val,y.val⟫^2)
  rw [C_apply,mul_pow,← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq]
  simp [Quaternion.inner_def,hx,hy]
  ring

theorem C_orth (x y : Vertical) (h : ⟪x,y⟫ = 0) :
    ‖C x y‖^2 = 4*(‖x‖*‖y‖)^2 := by rw [C_norm,h]; ring

#print axioms C_orth
#print axioms C_jac
end Diameter.SouthCheck
