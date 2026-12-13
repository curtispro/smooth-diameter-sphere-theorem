import Formal.DoubleWarp

/-! Actual orthonormal frame for the projected hemisphere, its bracket,
and the first derivative used in the cap jet. -/
noncomputable section
open scoped RealInnerProductSpace
open Diameter.DoubleWarp Filter Topology
namespace Diameter.SouthCheck.Round
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {p : E}

def d (p : E) := 1 + Real.sqrt (heightSq 1 p)
def coeff (p y : E) := ⟪p,y⟫ / d p
def basis (p y : E) := y - coeff p y • p

theorem pos (p : E) : 0 < d p := by unfold d; positivity

theorem radial (h : 0 < heightSq 1 p) (y : E) :
    ⟪p,basis p y⟫ = Real.sqrt (heightSq 1 p) * ⟪p,y⟫ := by
  have hp := pos p
  rw [basis,inner_sub_right,real_inner_smul_right,coeff]
  field_simp
  have hs := Real.sq_sqrt h.le
  unfold d
  unfold heightSq at hs ⊢
  linear_combination -⟪p,y⟫*hs

theorem orthogonal (h : 0 < heightSq 1 p) (x y : E) :
    roundPair 1 p (basis p x) (basis p y) = ⟪x,y⟫ := by
  have hp := pos p
  have H := Real.sqrt_pos.mpr h
  rw [roundPair,radial h,radial h,mul_mul_mul_comm,Real.mul_self_sqrt h.le,
    mul_div_cancel_left₀ _ h.ne']
  simp only [basis,coeff,inner_sub_right,inner_sub_left,real_inner_smul_right,
    real_inner_smul_left,real_inner_comm p x]
  field_simp
  have hs := Real.sq_sqrt h.le
  unfold d
  unfold heightSq at hs ⊢
  linear_combination (⟪p,x⟫*⟪p,y⟫)*hs

def D (p x y : E) :=
  -((⟪x,y⟫ * d p - ⟪p,y⟫ * (-⟪p,x⟫ / Real.sqrt (heightSq 1 p))) / d p^2) • p -
    coeff p y • x

theorem derivative (h : 0 < heightSq 1 p) (x y : E) :
    HasDerivAt (fun t => basis (line p x t) y) (D p x y) 0 := by
  have h₁ := (line_deriv p x).inner ℝ (hasDerivAt_const (0:ℝ) y)
  have h₂ := (chart_deriv h x).fst.const_add (1:ℝ)
  have hd : HasDerivAt (fun t => d (line p x t)) (-⟪p,x⟫/Real.sqrt (heightSq 1 p)) 0 := h₂
  have hc := h₁.div hd (by rw [line_zero]; exact (pos p).ne')
  refine ((hc.smul (line_deriv p x)).const_sub y).congr_deriv ?_
  simp only [Pi.div_apply,line_zero,inner_zero_right,zero_add,coeff,D]
  module

def structureFn (p x y : E) := coeff p x • y - coeff p y • x

theorem bracket (h : 0 < heightSq 1 p) (x y : E) :
    D p (basis p x) y - D p (basis p y) x = basis p (structureFn p x y) := by
  have h₀ : ⟪p,structureFn p x y⟫ = 0 := by
    simp only [structureFn,coeff,inner_sub_right,real_inner_smul_right]
    ring
  have h₁ : ⟪basis p x,y⟫ = ⟪basis p y,x⟫ := by
    simp only [basis,coeff,inner_sub_left,real_inner_smul_left,real_inner_comm x y]
    ring
  have h₂ : ⟪p,y⟫ * (-⟪p,basis p x⟫ / Real.sqrt (heightSq 1 p)) =
      ⟪p,x⟫ * (-⟪p,basis p y⟫ / Real.sqrt (heightSq 1 p)) := by
    rw [radial h,radial h]
    ring
  have hz : basis p (structureFn p x y) = structureFn p x y := by
    rw [basis,coeff,h₀,zero_div,zero_smul,sub_zero]
  rw [D,D,h₁,h₂,hz]
  unfold basis structureFn
  module

theorem derivative_bracket (a x y z : E) :
    HasDerivAt (fun t => ⟪structureFn (line 0 a t) x y,z⟫)
      ((⟪a,x⟫*⟪y,z⟫ - ⟪a,y⟫*⟪x,z⟫)/2) 0 := by
  have h : 0 < heightSq 1 (0:E) := by simp [heightSq]
  have hd : HasDerivAt (fun t => d (line 0 a t)) (-⟪(0:E),a⟫/Real.sqrt (heightSq 1 (0:E))) 0 :=
    (chart_deriv h a).fst.const_add 1
  have hc (y : E) := ((line_deriv 0 a).inner ℝ (hasDerivAt_const (0:ℝ) y)).div hd
    (by rw [line_zero]; exact (pos _).ne')
  refine ((((hc x).smul_const y).sub ((hc y).smul_const x)).inner ℝ
    (hasDerivAt_const (0:ℝ) z)).congr_deriv ?_
  simp [d,heightSq,real_inner_smul_left,inner_sub_left]
  ring

#print axioms derivative
#print axioms orthogonal
#print axioms bracket
#print axioms derivative_bracket
end Diameter.SouthCheck.Round
