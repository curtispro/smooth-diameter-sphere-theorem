import Formal.SouthCheckTransport

/-! The structure functions of the lifted frame and their full jet at
the chart center. These functions are expressed using the bracket of the
moving frame on the base and the curvature of the coordinate potential. -/
open scoped RealInnerProductSpace Quaternion ContDiff
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000
namespace Diameter.SouthCheck.Lift
open Round DoubleWarp CapKoszul
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
local notation "T" => E × Vertical

def coeffs (B : E → One E Vertical) (P : Fields E Vertical) (e A : ℝ)
    (p : E) (q : ℍ) (x y : T) : T :=
  (structureFn p x.1 y.1,
    (-radius P e A p) • turn q (inBasis B p x.1 y.1) -
    shape P e A p x.1 • y.2 + shape P e A p y.1 • x.2 +
    (radius P e A p)⁻¹ • C x.2 y.2)

theorem scalar (B : E → One E Vertical) (P : Fields E Vertical) (e A : ℝ)
    (p : E) (q : ℍ) (x y w : T) :
    pair (coeffs B P e A p q x y) w =
    ⟪structureFn p x.1 y.1,w.1⟫ - radius P e A p * ⟪turn q (inBasis B p x.1 y.1),w.2⟫ -
    shape P e A p x.1 * ⟪y.2,w.2⟫ + shape P e A p y.1 * ⟪x.2,w.2⟫ +
    (radius P e A p)⁻¹ * ⟪C x.2 y.2,w.2⟫ := by
  simp only [CapKoszul.pair,coeffs,inner_add_left,inner_sub_left,real_inner_smul_left]
  ring

variable (B : E → One E Vertical) (z : ℝ) (g : E) (hb : ContDiffAt ℝ ∞ B 0)
    (e A : ℝ)

theorem center_coeffs (x y : T) :
    let P := atCenter B z g hb
    coeffs B P e A 0 1 x y = P.b e A x y := by
  intro P
  simp only [coeffs,structureFn,Round.coeff,inner_zero_left,zero_div,zero_smul,sub_zero,
    radius_origin,shape_origin,turn_one,inBasis,at_origin,Fields.b,one_div]
  rfl

theorem deriv_coeffs (he : 0 < e) (a x y w : T) :
    let P := atCenter B z g hb
    HasDerivAt (fun t => pair (coeffs B P e A (line 0 a.1 t)
      (line 1 (direction B (P.r e A) a).val t) x y) w) (P.db e A a x y w) 0 := by
  intro P
  simp only [scalar]
  have hr := origin_deriv P e A a.1
  have hi := hr.inv (by rw [line_zero,radius_origin]; exact (P.radius_pos e A he).ne')
  have hw := (transported B z g hb e A a x.1 y.1).inner ℝ (hasDerivAt_const (0:ℝ) w.2)
  have hs := (derivative_bracket a.1 x.1 y.1 w.1).fun_sub (hr.fun_mul hw)
  have ht := hs.fun_sub ((shape_deriv P e A a.1 x.1).mul_const ⟪y.2,w.2⟫)
  have hu := ht.fun_add ((shape_deriv P e A a.1 y.1).mul_const ⟪x.2,w.2⟫)
  refine (hu.fun_add (hi.mul_const ⟪C x.2 y.2,w.2⟫)).congr_deriv ?_
  simp only [line_zero,radius_origin,turn_one,inBasis,at_origin,inner_zero_right,zero_add,sub_eq_add_neg,
    Fields.db,Fields.dr,Fields.dt,Fields.t,neg_div,neg_mul]
  rfl

#print axioms deriv_coeffs
end Diameter.SouthCheck.Lift
