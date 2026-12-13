import Formal.SouthCheckRound
import Formal.SouthCheckConnection

/-! Ordinary derivatives of horizontal lifts and normalized fundamental
fields in the orthographic chart of the spherical base and the ambient
quaternion coordinates of the group. -/
open scoped Quaternion RealInnerProductSpace ContDiff
open Filter Topology
noncomputable section
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1000000
namespace Diameter.SouthCheck.Lift
open Round DoubleWarp
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {B : E → One E Vertical} {p : E} {r : E → ℝ}

def horiz (B : E → One E Vertical) (p : E) (q : ℍ) (x : E) : E × ℍ :=
  (basis p x, - (B p (basis p x)).val * q)
def vert (r : E → ℝ) (p : E) (q : ℍ) (u : Vertical) : E × ℍ :=
  (0,(r p)⁻¹ • (q * u.val))

def DH (B : E → One E Vertical) (p : E) (q : ℍ) (Z : E × ℍ) (x : E) : E × ℍ :=
  (D p Z.1 x,-(fderiv ℝ B p Z.1 (basis p x) + B p (D p Z.1 x)).val * q -
    (B p (basis p x)).val * Z.2)
def DW (r : E → ℝ) (p : E) (q : ℍ) (Z : E × ℍ) (u : Vertical) : E × ℍ :=
  (0,(-fderiv ℝ r p Z.1/(r p)^2) • (q*u.val) + (r p)⁻¹ • (Z.2*u.val))

theorem apply_deriv {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {F : E → One E V} (h : 0 < heightSq 1 p) (hb : DifferentiableAt ℝ F p)
    (y x : E) :
    HasDerivAt (fun t => F (line p y t) (basis (line p y t) x))
      (fderiv ℝ F p y (basis p x) + F p (D p y x)) 0 := by
  have hm := hb.hasFDerivAt.comp_hasDerivAt_of_eq 0 (line_deriv p y) (by simp)
  refine (hm.clm_apply (derivative h y x)).congr_deriv ?_
  simp [Function.comp_apply,add_comm]

theorem deriv_horiz (h : 0 < heightSq 1 p) (hb : DifferentiableAt ℝ B p)
    (q : ℍ) (Z : E × ℍ) (x : E) :
    HasDerivAt (fun t => horiz B (line p Z.1 t) (line q Z.2 t) x) (DH B p q Z x) 0 := by
  have hx := derivative h Z.1 x
  have hv := Differential.space.subtypeL.hasFDerivAt.comp_hasDerivAt 0 (apply_deriv h hb Z.1 x)
  refine hx.prodMk ((hv.neg.fun_mul (line_deriv q Z.2)).congr_deriv ?_)
  simp [Function.comp_apply,sub_eq_add_neg]

theorem deriv_vert (hr : DifferentiableAt ℝ r p) (h : 0 < r p)
    (q : ℍ) (Z : E × ℍ) (u : Vertical) :
    HasDerivAt (fun t => vert r (line p Z.1 t) (line q Z.2 t) u) (DW r p q Z u) 0 := by
  have hm := hr.hasFDerivAt.comp_hasDerivAt_of_eq 0 (line_deriv p Z.1) (by simp)
  have hv := (hm.inv (by simpa using h.ne')).fun_smul ((line_deriv q Z.2).mul_const u.val)
  refine (hasDerivAt_const (0:ℝ) (0:E)).prodMk (hv.congr_deriv ?_)
  simp [Function.comp_apply]
  module

theorem hh (h : 0 < heightSq 1 p) (B : E → One E Vertical)
    (q : ℍ) (x y : E) :
    DH B p q (horiz B p q x) y - DH B p q (horiz B p q y) x =
    horiz B p q (structureFn p x y) +
      (0,-(curvature B p (basis p x) (basis p y)).val * q) := by
  apply Prod.ext
  · simpa only [DH,horiz,Prod.fst_sub,Prod.fst_add,add_zero] using bracket h x y
  · simp only [DH,horiz,Prod.snd_sub,Prod.snd_add,← bracket h,curvature,omega_apply,
      show ∀ a b : Vertical, (Ops.br a b).val = a.val*b.val-b.val*a.val from C_apply,
      map_sub,Submodule.coe_add,Submodule.coe_sub]
    noncomm_ring

theorem hv (B : E → One E Vertical) (r : E → ℝ) (p : E) (q : ℍ) (x : E) (u : Vertical) :
    DW r p q (horiz B p q x) u - DH B p q (vert r p q u) x =
      (0, (-fderiv ℝ r p (basis p x)/(r p)^2) • (q*u.val)) := by
  have hD : D p 0 x = 0 := by simp [D]
  apply Prod.ext
  · simp [DW,DH,vert,hD]
  · simp [DW,DH,horiz,vert,hD,Algebra.mul_smul_comm,mul_assoc]

theorem vv (r : E → ℝ) (p : E) (q : ℍ) (u v : Vertical) :
    DW r p q (vert r p q u) v - DW r p q (vert r p q v) u =
      (r p)⁻¹ • vert r p q (C u v) := by
  apply Prod.ext
  · simp [DW,vert]
  · simp [DW,vert,C_apply,Algebra.smul_mul_assoc,mul_assoc,mul_sub,smul_sub]

#print axioms hh
#print axioms hv
#print axioms vv
end Diameter.SouthCheck.Lift
