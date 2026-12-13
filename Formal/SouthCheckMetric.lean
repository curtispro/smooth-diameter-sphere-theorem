import Formal.SouthCheckLift
import Formal.SouthCheckHeight

/-! Local connection metric in horizontal coordinates and the moving
orthonormal frame used in the Koszul computation. The quaternion position
can be differentiated as an ambient parameter at unit quaternions. -/
open scoped RealInnerProductSpace Quaternion ContDiff
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000
namespace Diameter.SouthCheck.Lift
open Round DoubleWarp CapKoszul
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
local notation "T" => E × Vertical

variable (B : E → One E Vertical) (r : E → ℝ) (p : E) (q : ℍ)

def moving (x : T) : E × ℍ := horiz B p q x.1 + vert r p q x.2

def speed (Z : E × ℍ) : ℍ := Z.2 + (B p Z.1).val * q

def metric (Z W : E × ℍ) : ℝ :=
  roundPair 1 p Z.1 W.1 + (r p)^2 * ⟪speed B p q Z,speed B p q W⟫

theorem speed_eq (x : T) :
    speed B p q (moving B r p q x) = (r p)⁻¹ • (q * x.2.val) := by
  simp [speed,moving,horiz,vert]

theorem metric_eq (h : 0 < heightSq 1 p) (hq : ‖q‖ = 1) (hr : 0 < r p) (x y : T) :
    metric B r p q (moving B r p q x) (moving B r p q y) = pair x y := by
  have hi : ⟪q*x.2.val,q*y.2.val⟫ = ⟪x.2,y.2⟫ := by
    change ⟪q*x.2.val,q*y.2.val⟫ = ⟪x.2.val,y.2.val⟫
    simp only [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
      ← mul_add,norm_mul,hq,one_mul]
  rw [metric,speed_eq,speed_eq,real_inner_smul_left,real_inner_smul_right,hi,CapKoszul.pair]
  simp only [moving,horiz,vert,Prod.fst_add,add_zero,orthogonal h]
  field_simp

def jet (Z : E × ℍ) (y : T) : E × ℍ := DH B p q Z y.1 + DW r p q Z y.2

theorem jet_deriv (h : 0 < heightSq 1 p) (hb : DifferentiableAt ℝ B p)
    (hd : DifferentiableAt ℝ r p) (hr : 0 < r p) (Z : E × ℍ) (y : T) :
    HasDerivAt (fun t => moving B r (line p Z.1 t) (line q Z.2 t) y)
      (jet B r p q Z y) 0 :=
  (deriv_horiz h hb _ _ _).fun_add (deriv_vert hd hr _ _ _)

theorem jet_add (Z W : E × ℍ) (y : T) :
    jet B r p q (Z+W) y = jet B r p q Z y + jet B r p q W y := by
  have hD : D p (Z.1+W.1) y.1 = D p Z.1 y.1 + D p W.1 y.1 := by
    simp only [D,inner_add_left,inner_add_right]
    module
  apply Prod.ext
  · simp [jet,DH,DW,hD]
  · simp only [jet,DH,DW,Prod.fst_add,Prod.snd_add,hD,map_add,ContinuousLinearMap.add_apply,
      Submodule.coe_add,add_mul,mul_add,neg_add,add_div,add_smul,smul_add]
    abel

omit [InnerProductSpace ℝ E] in
theorem vert_add (u v : Vertical) : vert r p q (u+v) = vert r p q u + vert r p q v := by
  apply Prod.ext <;> simp [vert,mul_add,smul_add]
omit [InnerProductSpace ℝ E] in
theorem vert_sub (u v : Vertical) : vert r p q (u-v) = vert r p q u - vert r p q v := by
  apply Prod.ext <;> simp [vert,mul_sub,smul_sub]
theorem vert_mul (c : ℝ) (u : Vertical) : vert r p q (c • u) = c • vert r p q u := by
  apply Prod.ext <;> simp [vert,Algebra.mul_smul_comm,smul_comm c]

variable (P : Fields E Vertical) (e A : ℝ)

theorem rd (h : 0 < heightSq 1 p) :
    DifferentiableAt ℝ (radius P e A) p := by
  have hh : DifferentiableAt ℝ (height P) p := by
    unfold height
    exact ((DifferentiableAt.sqrt (show DifferentiableAt ℝ (heightSq 1) p from differentiableAt_const _ |>.sub (differentiableAt_id.inner ℝ differentiableAt_id)) h.ne').mul_const P.z).add
      ((differentiableAt_const _).inner ℝ differentiableAt_id)
  unfold radius
  fun_prop

theorem logr (h : 0 < heightSq 1 p) (x : E) :
    fderiv ℝ (radius P e A) p (basis p x) = radius P e A p * shape P e A p x :=
  ((rd p P e A h).hasFDerivAt.comp_hasDerivAt_of_eq 0 (line_deriv p (basis p x))
    (by simp)).unique (radius_deriv P e A h x)

#print axioms metric_eq
#print axioms jet_deriv
end Diameter.SouthCheck.Lift
