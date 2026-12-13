import Formal.SouthCheckScalar

/-! A genuine curve on the group, tangent to the lifted vector, and the
derivative of the structure functions restricted to the group. -/
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000
namespace Diameter.SouthCheck.Lift
open Round DoubleWarp CapKoszul Filter
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
local notation "T" => E × Vertical

def unitPath (v : Vertical) (t : ℝ) := ‖line 1 v.val t‖⁻¹ • line 1 v.val t

@[simp] theorem unit_zero (v : Vertical) : unitPath v 0 = 1 := by simp [unitPath]

theorem on_sphere (v : Vertical) (t : ℝ) : ‖unitPath v t‖ = 1 := by
  have hn : line 1 v.val t ≠ 0 := by
    intro h
    have hv : v.val.re = 0 := v.property
    have := congrArg (fun q : ℍ => q.re) h
    simp [line,hv] at this
  rw [unitPath,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]

theorem departure (v : Vertical) : HasDerivAt (unitPath v) v.val 0 := by
  have h := line_deriv (1:ℍ) v.val
  have hv : v.val.re = 0 := v.property
  have hn : HasDerivAt (fun t => ‖line 1 v.val t‖) 0 0 := by
    simpa [Real.sqrt_sq (norm_nonneg _),Quaternion.inner_def,hv] using
      h.norm_sq.sqrt (by simp)
  refine ((hn.inv (by simp)).fun_smul h).congr_deriv ?_
  simp

theorem turn_along {f : ℝ → Vertical} {d : Vertical} (v : Vertical)
    (hf : HasDerivAt f d 0) :
    HasDerivAt (fun t => turn (unitPath v t) (f t)) (d - C v (f 0)) 0 := by
  have hq := departure v
  have h := Differential.space.subtypeL.hasFDerivAt.comp_hasDerivAt 0 hf
  have hs : HasDerivAt (fun t => star (unitPath v t)) (star v.val) 0 :=
    Differential.conjStar.hasFDerivAt.comp_hasDerivAt 0 hq
  have hm := project.hasFDerivAt.comp_hasDerivAt 0 ((hs.fun_mul h).fun_mul hq)
  refine hm.congr_deriv ?_
  have hv : v.val.re = 0 := v.property
  simp only [Function.comp_apply,unit_zero,Quaternion.star_eq_neg.mpr hv,star_one,one_mul,mul_one]
  change project (-(v.val) * (f 0).val + d.val + (f 0).val * v.val) = _
  have hh : -(v.val) * (f 0).val + d.val + (f 0).val * v.val = (d - C v (f 0)).val := by
    rw [Submodule.coe_sub,C_apply,neg_mul]
    abel
  rw [hh]
  have hm := turn_one (d - C v (f 0))
  simpa only [turn,star_one,mul_one,one_mul] using hm

theorem transported_along (B : E → One E Vertical) (z : ℝ) (g : E) (hb : ContDiffAt ℝ ∞ B 0)
    (e A : ℝ) (a : E × Vertical) (x y : E) :
    let P := atCenter B z g hb
    HasDerivAt (fun t => turn (unitPath (direction B (P.r e A) a) t)
      (inBasis B (line 0 a.1 t) x y)) (P.dw e A a x y) 0 := by
  intro P
  refine (turn_along _ (inBasis_deriv B z g hb a.1 x y)).congr_deriv ?_
  simp only [line_zero,inBasis,at_origin,direction,map_add,map_smul,map_neg,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.neg_apply,
    Fields.dw,neg_div,one_div,neg_smul]
  change P.D a.1 x y - C (B 0 a.1) (curvature B 0 x y) -
    (-C (B 0 a.1) (curvature B 0 x y) + (P.r e A)⁻¹ • C a.2 (curvature B 0 x y)) =
     P.D a.1 x y + -((P.r e A)⁻¹ • C a.2 (curvature B 0 x y))
  abel

variable (B : E → One E Vertical) (z : ℝ) (g : E) (hb : ContDiffAt ℝ ∞ B 0)
    (e A : ℝ)

theorem deriv_along (he : 0 < e) (a x y w : T) :
    let P := atCenter B z g hb
    HasDerivAt (fun t => pair (coeffs B P e A (line 0 a.1 t)
      (unitPath (direction B (P.r e A) a) t) x y) w) (P.db e A a x y w) 0 := by
  intro P
  simp only [scalar]
  have hr := origin_deriv P e A a.1
  have hi := hr.inv (by rw [line_zero,radius_origin]; exact (P.radius_pos e A he).ne')
  have hw := (transported_along B z g hb e A a x.1 y.1).inner ℝ (hasDerivAt_const (0:ℝ) w.2)
  have hs := (derivative_bracket a.1 x.1 y.1 w.1).fun_sub (hr.fun_mul hw)
  have ht := hs.fun_sub ((shape_deriv P e A a.1 x.1).mul_const ⟪y.2,w.2⟫)
  have hu := ht.fun_add ((shape_deriv P e A a.1 y.1).mul_const ⟪x.2,w.2⟫)
  refine (hu.fun_add (hi.mul_const ⟪C x.2 y.2,w.2⟫)).congr_deriv ?_
  simp only [line_zero,unit_zero,radius_origin,turn_one,inBasis,at_origin,inner_zero_right,zero_add,sub_eq_add_neg,
    Fields.db,Fields.dr,Fields.dt,Fields.t,neg_div,neg_mul]
  rfl

#print axioms deriv_along
end Diameter.SouthCheck.Lift
