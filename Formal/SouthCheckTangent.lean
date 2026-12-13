import Formal.SouthCheckMetric
import Formal.Twisting

/-! The moving frame is tangent to the group and spans the tangent space
at the chart center. Its metric agrees with the principal-bundle formula
and is preserved by right translation to the identity section. -/
open scoped RealInnerProductSpace Quaternion
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 150000
namespace Diameter.SouthCheck.Lift
open Round DoubleWarp
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (B : E → One E Vertical) (r : E → ℝ) (p : E) (q : ℍ)

theorem tangent (hq : ‖q‖ = 1) (a : E × Vertical) :
    (star q * (moving B r p q a).2).re = 0 := by
  have ht : star q * q = 1 := by
    rw [Quaternion.star_mul_self,Quaternion.normSq_eq_norm_mul_self,hq,one_mul,Quaternion.coe_one]
  have hc (v : Vertical) : (star q * v.val * q).re = 0 := by
    apply Quaternion.star_eq_neg.mp
    simp [star_mul,Quaternion.star_eq_neg.mpr (show v.val.re = 0 from v.property),mul_assoc]
  simp only [moving,horiz,vert,Prod.snd_add,mul_add,Algebra.mul_smul_comm,← mul_assoc,ht,one_mul,
    mul_neg,neg_mul]
  rw [Quaternion.re_add,Quaternion.re_neg,hc]
  simp [show a.2.val.re = 0 from a.2.property]

theorem span_at_center (hr : 0 < r 0) (Z : E × ℍ) (h : Z.2.re = 0) :
    ∃ a : E × Vertical, moving B r 0 1 a = Z := by
  refine ⟨(Z.1,r 0 • ((⟨Z.2,h⟩ : Vertical) + B 0 Z.1)),?_⟩
  apply Prod.ext
  · simp [moving,horiz,vert]
  · change -(B 0 (basis 0 Z.1)).val * 1 +
      (r 0)⁻¹ • ((1:ℍ) * (r 0 • (Z.2+(B 0 Z.1).val))) = Z.2
    rw [at_origin,mul_one,one_mul,smul_smul,inv_mul_cancel₀ hr.ne',one_smul]
    abel

theorem principal (hq : ‖q‖ = 1) (Z : E × ℍ) :
    metric B r p q Z Z = roundPair 1 p Z.1 Z.1 +
      (r p)^2 * ‖Twisting.omega (B p Z.1).val q Z.2‖^2 := by
  have h : Twisting.omega (B p Z.1).val q Z.2 = q⁻¹ * speed B p q Z := by
    simp [Twisting.omega,speed,mul_add,mul_assoc,add_comm]
  rw [metric,real_inner_self_eq_norm_sq,h,norm_mul,norm_inv,hq,inv_one,one_mul]

theorem translate (hq : ‖q‖ = 1) (Z : E × ℍ) :
    metric B r p q Z Z = metric B r p 1 (Z.1,Z.2*star q) (Z.1,Z.2*star q) := by
  have ht : q * star q = 1 := by
    rw [Quaternion.self_mul_star,Quaternion.normSq_eq_norm_mul_self,hq,one_mul,Quaternion.coe_one]
  have hs : speed B p 1 (Z.1,Z.2*star q) = speed B p q Z * star q := by
    simp [speed,add_mul,mul_assoc,ht]
  rw [metric,metric,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,hs,norm_mul,
    Quaternion.norm_star,hq,mul_one]

#print axioms tangent
#print axioms span_at_center
#print axioms principal
#print axioms translate
end Diameter.SouthCheck.Lift
