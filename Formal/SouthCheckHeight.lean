import Formal.SouthCheckRound
import Formal.SouthCheckJet

/-! Height, exponential radius and connection-metric structural
coefficients in an orthonormal frame of the unit round base. -/
open scoped RealInnerProductSpace ContDiff
open Filter Topology
noncomputable section
namespace Diameter.SouthCheck.Round
open DoubleWarp
variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {p : E}

@[simp] theorem at_origin (x : E) : basis 0 x = x := by simp [basis]

theorem basis_deriv (x y : E) :
    HasDerivAt (fun t => basis (line 0 x t) y) 0 0 := by
  simpa [D,coeff] using derivative (show 0 < heightSq 1 (0:E) by simp [heightSq]) x y

variable (P : Fields E V) (e A : ℝ)
def height (p : E) := Real.sqrt (heightSq 1 p) * P.z + ⟪P.grad,p⟫
def radius (p : E) := Real.sqrt e * Real.exp (e*A*height P p/2)
def shape (p x : E) := e*A/2 * (-P.z*⟪p,x⟫ + ⟪P.grad,basis p x⟫)

@[simp] theorem height_origin : height P 0 = P.z := by simp [height,heightSq]
@[simp] theorem radius_origin : radius P e A 0 = P.r e A := by
  rw [radius,height_origin,Fields.r]
@[simp] theorem shape_origin (x : E) : shape P e A 0 x = P.t e A (x,0) := by
  simp [shape,Fields.t,Fields.th,real_inner_smul_left]

theorem shape_deriv (x y : E) :
    HasDerivAt (fun t => shape P e A (line 0 x t) y) (P.dt e A (x,0) y) 0 := by
  have h := (line_deriv 0 x).inner ℝ (hasDerivAt_const (0:ℝ) y)
  have hg := (hasDerivAt_const (0:ℝ) P.grad).inner ℝ (basis_deriv x y)
  refine (((h.const_mul (-P.z)).add hg).const_mul (e*A/2)).congr_deriv ?_
  simp [Fields.dt]
  ring

theorem height_deriv (h : 0 < heightSq 1 p) (x : E) :
    HasDerivAt (fun t => height P (line p (basis p x) t))
      (-P.z * ⟪p,x⟫ + ⟪P.grad,basis p x⟫) 0 := by
  have hd : HasDerivAt (fun t => Real.sqrt (heightSq 1 (line p (basis p x) t)))
      (-⟪p,basis p x⟫/Real.sqrt (heightSq 1 p)) 0 :=
    (chart_deriv h (basis p x)).fst
  have hg := (hasDerivAt_const (0:ℝ) P.grad).inner ℝ (line_deriv p (basis p x))
  refine ((hd.mul_const P.z).add hg).congr_deriv ?_
  rw [radial h,inner_zero_left,add_zero]
  have hh := Real.sqrt_pos.mpr h
  field_simp

theorem radius_deriv (h : 0 < heightSq 1 p) (x : E) :
    HasDerivAt (fun t => radius P e A (line p (basis p x) t))
      (radius P e A p * shape P e A p x) 0 := by
  have hm := (((height_deriv P h x).const_mul (e*A)).div_const 2).exp
  refine (hm.const_mul (Real.sqrt e)).congr_deriv ?_
  rw [line_zero,radius,shape]
  ring

theorem origin_deriv (x : E) :
    HasDerivAt (fun t => radius P e A (line 0 x t)) (P.dr e A (x,0)) 0 := by
  simpa only [at_origin,radius_origin,shape_origin,Fields.dr] using
    radius_deriv P e A (show 0 < heightSq 1 (0:E) by simp [heightSq]) x

#print axioms radius_deriv
#print axioms shape_deriv
end Diameter.SouthCheck.Round
