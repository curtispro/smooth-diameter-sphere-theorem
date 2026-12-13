import Formal.SouthCheckHeight
import Formal.SouthCheckConnection

/-! Differentiating the curvature coefficients of the moving frame.
The conjugation by the group coordinate is essential and accounts for
the vertical bracket term in the derivative of the two-form. -/
open scoped RealInnerProductSpace Quaternion ContDiff
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000
namespace Diameter.SouthCheck.Lift
open Round DoubleWarp
variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Ops V]

def inBasis (B : E → One E V) (p x y : E) := curvature B p (basis p x) (basis p y)

theorem inBasis_deriv (B : E → One E V) (z : ℝ) (g : E) (hb : ContDiffAt ℝ ∞ B 0)
    (a x y : E) :
    HasDerivAt (fun t => inBasis B (line 0 a t) x y)
      ((atCenter B z g hb).D a x y - Ops.br (B 0 a) (curvature B 0 x y)) 0 := by
  have hB := (hb.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0
    (line_deriv 0 a) (by simp)
  have hP := ((hb.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0
    (line_deriv 0 a) (by simp)
  have X := basis_deriv a x
  have Y := basis_deriv a y
  have hp := ((hP.clm_apply X).clm_apply Y).fun_sub ((hP.clm_apply Y).clm_apply X)
  have hc := (Ops.br.hasFDerivAt.comp_hasDerivAt 0 (hB.clm_apply X)).clm_apply (hB.clm_apply Y)
  refine (hp.fun_add hc).congr_deriv ?_
  simp only [Function.comp_apply,line_zero,at_origin,map_zero,add_zero]
  rw [Ops.anti (B 0 x)]
  change _ = Domega _ _ _ a x y - Ops.br _ _
  rw [Domega_apply,curvature]
  abel

def turn (q : ℍ) (v : Vertical) := project (star q * v.val * q)

theorem turn_val (q : ℍ) (v : Vertical) : (turn q v).val = star q * v.val * q := by
  have hv : v.val.re = 0 := v.property
  have hm : (star q * v.val * q).re = 0 := by
    apply Quaternion.star_eq_neg.mp
    simp [star_mul,Quaternion.star_eq_neg.mpr hv,mul_assoc]
  change (star q * v.val * q).im = _
  apply Quaternion.ext <;> simp [hm]

@[simp] theorem turn_one (v : Vertical) : turn 1 v = v := by
  apply Subtype.ext
  simp [turn_val]

theorem turn_deriv {f : ℝ → Vertical} {d : Vertical} (v : Vertical)
    (hf : HasDerivAt f d 0) :
    HasDerivAt (fun t => turn (line 1 v.val t) (f t)) (d - C v (f 0)) 0 := by
  have hq := line_deriv (1:ℍ) v.val
  have h := Differential.space.subtypeL.hasFDerivAt.comp_hasDerivAt 0 hf
  have hs : HasDerivAt (fun t => star (line (1:ℍ) v.val t)) (star v.val) 0 :=
    Differential.conjStar.hasFDerivAt.comp_hasDerivAt 0 hq
  have hm := project.hasFDerivAt.comp_hasDerivAt 0 ((hs.fun_mul h).fun_mul hq)
  refine hm.congr_deriv ?_
  have hv : v.val.re = 0 := v.property
  simp only [Function.comp_apply,line_zero,Quaternion.star_eq_neg.mpr hv,star_one,one_mul,mul_one]
  change project (-(v.val) * (f 0).val + d.val + (f 0).val * v.val) = _
  have hh : -(v.val) * (f 0).val + d.val + (f 0).val * v.val = (d - C v (f 0)).val := by
    rw [Submodule.coe_sub,C_apply,neg_mul]
    abel
  rw [hh]
  have hm := turn_one (d - C v (f 0))
  simpa only [turn,star_one,mul_one,one_mul] using hm

def direction (B : E → One E Vertical) (r : ℝ) (a : E × Vertical) : Vertical :=
  -B 0 a.1 + r⁻¹ • a.2

theorem transported (B : E → One E Vertical) (z : ℝ) (g : E) (hb : ContDiffAt ℝ ∞ B 0)
    (e A : ℝ) (a : E × Vertical) (x y : E) :
    let P := atCenter B z g hb
    HasDerivAt (fun t => turn (line 1 (direction B (P.r e A) a).val t)
      (inBasis B (line 0 a.1 t) x y)) (P.dw e A a x y) 0 := by
  intro P
  refine (turn_deriv _ (inBasis_deriv B z g hb a.1 x y)).congr_deriv ?_
  simp only [line_zero,inBasis,at_origin,direction,map_add,map_smul,map_neg,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.neg_apply,
    Fields.dw,neg_div,one_div,neg_smul]
  change P.D a.1 x y - C (B 0 a.1) (curvature B 0 x y) -
    (-C (B 0 a.1) (curvature B 0 x y) + (P.r e A)⁻¹ • C a.2 (curvature B 0 x y)) =
     P.D a.1 x y + -((P.r e A)⁻¹ • C a.2 (curvature B 0 x y))
  abel

#print axioms transported
end Diameter.SouthCheck.Lift
