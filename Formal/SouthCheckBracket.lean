import Formal.SouthCheckMetric
import Formal.SouthCheckScalar

/-! The metric coefficients and their first derivatives come from the
Lie bracket computed by differentiating the actual lifted fields. -/
open scoped RealInnerProductSpace Quaternion ContDiff
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000
namespace Diameter.SouthCheck.Lift
open Round DoubleWarp CapKoszul
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
local notation "T" => E × Vertical
variable (B : E → One E Vertical) (P : Fields E Vertical)
    (e A : ℝ) (p : E) (q : ℍ)
local notation "R" => radius P e A

theorem hh_frame (h : 0 < heightSq 1 p) (hr : 0 < R p) (hq : ‖q‖ = 1) (x y : E) :
    DH B p q (horiz B p q x) y - DH B p q (horiz B p q y) x =
    horiz B p q (structureFn p x y) +
      vert R p q ((-R p) • turn q (inBasis B p x y)) := by
  rw [hh h]
  congr 1
  have h₁ : q * star q = 1 := by
    rw [Quaternion.self_mul_star,Quaternion.normSq_eq_norm_mul_self,hq,one_mul,Quaternion.coe_one]
  apply Prod.ext
  · rfl
  · change -(inBasis B p x y).val * q =
      (R p)⁻¹ • (q * ((-R p) • (turn q (inBasis B p x y)).val))
    rw [turn_val,Algebra.mul_smul_comm,← mul_assoc q,← mul_assoc q,h₁,one_mul,
      smul_smul,mul_neg,inv_mul_cancel₀ hr.ne',neg_smul,one_smul,neg_mul]

theorem hv_frame (h : 0 < heightSq 1 p) (hr : 0 < R p) (x : E) (u : Vertical) :
    DW R p q (horiz B p q x) u - DH B p q (vert R p q u) x =
      (-shape P e A p x) • vert R p q u := by
  rw [hv,logr p P e A h]
  apply Prod.ext
  · simp [vert]
  · change (-(R p * shape P e A p x)/(R p)^2) • (q*u.val) =
      (-shape P e A p x) • ((R p)⁻¹ • (q*u.val))
    rw [smul_smul]
    congr 1
    field_simp

theorem lie (h : 0 < heightSq 1 p) (hr : 0 < R p) (hq : ‖q‖ = 1) (x y : T) :
    jet B R p q (moving B R p q x) y - jet B R p q (moving B R p q y) x =
      moving B R p q (coeffs B P e A p q x y) := by
  have hxy := hh_frame B P e A p q h hr hq x.1 y.1
  have hx := hv_frame B P e A p q h hr x.1 y.2
  have hy := hv_frame B P e A p q h hr y.1 x.2
  have hvv := vv R p q x.2 y.2
  rw [neg_smul] at hx hy
  simp only [moving,jet_add]
  simp only [jet,coeffs,vert_add,vert_sub]
  rw [vert_mul R p q (shape P e A p x.1),vert_mul R p q (shape P e A p y.1),
    vert_mul R p q (R p)⁻¹,← hvv,← neg_eq_iff_eq_neg.mpr hx,← neg_eq_iff_eq_neg.mpr hy]
  rw [eq_sub_iff_add_eq.mpr hxy.symm]
  abel

theorem lie_metric (h : 0 < heightSq 1 p) (hr : 0 < R p) (hq : ‖q‖ = 1) (x y w : T) :
    metric B R p q (jet B R p q (moving B R p q x) y - jet B R p q (moving B R p q y) x)
      (moving B R p q w) = pair (coeffs B P e A p q x y) w := by
  rw [lie B P e A p q h hr hq,metric_eq B R p q h hq hr]

#print axioms lie_metric
end Diameter.SouthCheck.Lift
