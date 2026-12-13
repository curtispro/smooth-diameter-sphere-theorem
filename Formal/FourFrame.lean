import Formal.Graph

/-!
# Reduction to four orthogonal vectors

We work with a real four-linear form R(x,y,z,w) = ⟨Riem(x,y)w,z⟩
on the algebraic direct sum. We specify the metric by the sum of the
inner products, independent of the default norm on a product in Lean.
Rotating within an orthonormal two-frame diagonalizes the compressed
projection. No division by a projected length is ever made.
-/
open scoped RealInnerProductSpace
noncomputable section
namespace Diameter.FourFrame

variable {T : Type*} [AddCommGroup T] [Module ℝ T]
abbrev Curv (T : Type*) [AddCommGroup T] [Module ℝ T] :=
  T →ₗ[ℝ] T →ₗ[ℝ] T →ₗ[ℝ] T →ₗ[ℝ] ℝ
structure Symm (R : Curv T) : Prop where
  first : ∀ a b c d, R a b c d = -R b a c d
  exchange : ∀ a b c d, R a b c d = R c d a b

def sectionQ (R : Curv T) (x y : T) := R x y x y

theorem rotate (R : Curv T) (sym : Symm R) (x y : T) (t : ℝ) :
    sectionQ R (x + t • y) (y - t • x) = (1+t^2)^2 * sectionQ R x y := by
  have aux (z w : T) : R (x + t • y) (y - t • x) z w = (1+t^2)*R x y z w := by
    have xx : R x x z w = 0 := by linarith only [sym.first x x z w]
    have yy : R y y z w = 0 := by linarith only [sym.first y y z w]
    simp only [map_add,map_sub,map_smul,LinearMap.add_apply,LinearMap.sub_apply,
      LinearMap.smul_apply,smul_eq_mul,xx,yy,sym.first y x z w]
    ring
  unfold sectionQ
  rw [aux,sym.exchange x y,aux]
  ring

/-- Six cross terms, with both mixed directions in their original order. -/
theorem expand (R : Curv T) (sym : Symm R) (A B C D : T) :
    sectionQ R (A+B) (C+D) =
    sectionQ R A C + sectionQ R A D + sectionQ R B C + sectionQ R B D +
    2*(R A C A D + R A C B C + R A C B D + R A D B C + R A D B D + R B C B D) := by
  simp only [sectionQ,map_add,LinearMap.add_apply]
  rw [sym.exchange A D A C, sym.exchange B C A C, sym.exchange B D A C,
    sym.exchange B C A D, sym.exchange B D A D, sym.exchange B D B C]
  ring

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem orthogonal_projection (x y : E) :
    ∃ t : ℝ, ⟪x + t • y,y - t • x⟫ = 0 := by
  let f : ℝ → ℝ := fun t => (1-t^2)*⟪x,y⟫ + t*(⟪y,y⟫-⟪x,x⟫)
  have cf : Continuous f := by unfold f; fun_prop
  have ht : f (-1) = -f 1 := by unfold f; ring
  have z : (0:ℝ) ∈ f '' Set.Icc (-1) 1 := by
    rcases le_total (0:ℝ) (f 1) with h|h
    · exact intermediate_value_Icc (by norm_num : (-1:ℝ) ≤ 1) cf.continuousOn
        ⟨by linarith only [ht,h],h⟩
    · exact intermediate_value_Icc' (by norm_num : (-1:ℝ) ≤ 1) cf.continuousOn
        ⟨h,by linarith only [ht,h]⟩
  obtain ⟨t,_,ht⟩ := z
  refine ⟨t,?_⟩
  rw [← ht]
  simp only [f, inner_add_left,inner_sub_right,real_inner_smul_right,real_inner_smul_left,
    real_inner_comm x y]
  ring

/-- All orthonormal frames reduce to pairs with orthogonal projections on
both summands. The premise permits zero vectors in any projected slot. -/
theorem reduction (R : Curv (E × V)) (sym : Symm R)
    (test : ∀ (x y : E) (u v : V), ⟪x,y⟫ = 0 → ⟪u,v⟫ = 0 →
      0 < ‖x‖^2 + ‖u‖^2 → 0 < ‖y‖^2 + ‖v‖^2 → 0 < sectionQ R (x,u) (y,v))
    (x y : E) (u v : V) (h₁ : ‖x‖^2 + ‖u‖^2 = 1)
    (h₂ : ‖y‖^2 + ‖v‖^2 = 1) (ho : ⟪x,y⟫ + ⟪u,v⟫ = 0) :
    0 < sectionQ R (x,u) (y,v) := by
  obtain ⟨t,ht⟩ := orthogonal_projection x y
  have hv : ⟪u + t • v, v - t • u⟫ = 0 := by
    simp only [inner_add_left,inner_sub_right,real_inner_smul_right,real_inner_smul_left,
      real_inner_comm x y,real_inner_comm u v,real_inner_self_eq_norm_sq] at ht ⊢
    linear_combination -ht + (1-t^2)*ho + t*h₂ - t*h₁
  have hz : (0:ℝ) < 1+t^2 := by positivity
  have hX : ‖x+t • y‖^2+‖u+t • v‖^2 = 1+t^2 := by
    simp only [← real_inner_self_eq_norm_sq,inner_add_left,inner_add_right,real_inner_smul_right,
      real_inner_smul_left,real_inner_comm x y,real_inner_comm u v] at h₁ h₂ ⊢
    linear_combination h₁ + t^2*h₂ + 2*t*ho
  have hY : ‖y-t • x‖^2+‖v-t • u‖^2 = 1+t^2 := by
    simp only [← real_inner_self_eq_norm_sq,inner_sub_left,inner_sub_right,real_inner_smul_right,
      real_inner_smul_left,real_inner_comm x y,real_inner_comm u v] at h₁ h₂ ⊢
    linear_combination h₂ + t^2*h₁ - 2*t*ho
  have p : 0 < sectionQ R ((x,u)+t • (y,v)) ((y,v)-t • (x,u)) :=
    test _ _ _ _ ht hv (hX.symm ▸ hz) (hY.symm ▸ hz)
  rw [rotate R sym] at p
  exact pos_of_mul_pos_right p (sq_nonneg _)

#print axioms reduction
#print axioms expand
end Diameter.FourFrame
