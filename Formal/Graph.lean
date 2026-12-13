import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! Horizontal-graph estimates. All norms are for the already rescaled
orthonormal components in the double warped product. -/
open scoped RealInnerProductSpace
noncomputable section
namespace Diameter.Graph
variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def area (x y : E) : ℝ := ⟪x,x⟫*⟪y,y⟫ - ⟪x,y⟫^2

def mixed (x y : E) (u v : V) : ℝ :=
  ⟪x,x⟫*⟪v,v⟫ + ⟪y,y⟫*⟪u,u⟫ - 2*⟪x,y⟫*⟪u,v⟫

theorem area_nonneg (x y : E) : 0 ≤ area x y := by
  rw [area,sub_nonneg,sq]
  exact real_inner_mul_inner_self_le x y

theorem area_shear (x y : E) (c : ℝ) : area x (y - c • x) = area x y := by
  simp only [area,inner_sub_left,inner_sub_right,real_inner_smul_left,
    real_inner_smul_right, real_inner_comm x y]
  ring

theorem mixed_shear (x y : E) (u v : V) (c : ℝ) :
    mixed x (y-c • x) u (v-c • u) = mixed x y u v := by
  simp only [mixed, inner_sub_left, inner_sub_right,real_inner_smul_left,
    real_inner_smul_right, real_inner_comm x y, real_inner_comm u v]
  ring

theorem mixed_le (T : E →ₗ[ℝ] V) {L : ℝ} (hb : ∀ x, ‖T x‖ ≤ L * ‖x‖)
    (x y : E) : mixed x y (T x) (T y) ≤ 2 * L^2 * area x y := by
  by_cases hx : x = 0
  · simp [hx,mixed,area]
  let c : ℝ := ⟪x,y⟫ / ⟪x,x⟫
  let z := y - c • x
  have hn : ⟪x,x⟫ ≠ 0 := by rw [real_inner_self_eq_norm_sq]; exact pow_ne_zero _ (norm_ne_zero_iff.mpr hx)
  have ho : ⟪x,z⟫ = 0 := by
    dsimp [z,c]
    rw [inner_sub_right,real_inner_smul_right,div_mul_cancel₀ _ hn,sub_self]
  rw [← mixed_shear x y (T x) (T y) c, ← area_shear x y c, ← T.map_smul, ← T.map_sub]
  change mixed x z (T x) (T z) ≤ 2 * L^2 * area x z
  simp only [mixed,area,ho,real_inner_self_eq_norm_sq]
  have aux (w : E) : ‖T w‖^2 ≤ (L * ‖w‖)^2 := pow_le_pow_left₀ (norm_nonneg _) (hb w) 2
  nlinarith only [mul_le_mul_of_nonneg_left (aux x) (sq_nonneg ‖z‖),
    mul_le_mul_of_nonneg_left (aux z) (sq_nonneg ‖x‖)]

theorem radial_le (T : E →ₗ[ℝ] V) {L : ℝ} (hb : ∀ x, ‖T x‖ ≤ L * ‖x‖)
    (x y : E) (a b : ℝ) :
    ‖a • T y - b • T x‖^2 ≤ L^2 * ‖a • y - b • x‖^2 := by
  rw [← T.map_smul, ← T.map_smul, ← T.map_sub, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hb _) _

/-- A rank drop of the infinitesimal action is immaterial. Orthogonality to
each orbit vector and the bound for K give the graph bound directly. -/
theorem graph_bound (T : E →ₗ[ℝ] V) (K : V →ₗ[ℝ] E) {F r : ℝ}
    (hF : 0 < F) (hr : 0 < r) (hK : ∀ w, ‖K w‖ ≤ 2*‖w‖)
    (orth : ∀ x w, F*⟪x,K w⟫ + r*⟪T x,w⟫ = 0)
    (x : E) : ‖T x‖ ≤ (2*F/r)*‖x‖ := by
  by_cases h : T x = 0
  · rw [h, norm_zero]; positivity
  have h0 := norm_pos_iff.mpr h
  have o := orth x (T x)
  rw [real_inner_self_eq_norm_sq] at o
  have h1 := (abs_real_inner_le_norm x (K (T x))).trans
    (mul_le_mul_of_nonneg_left (hK (T x)) (norm_nonneg _))
  have h2 := mul_le_mul_of_nonneg_left (neg_le_abs _ |>.trans h1) hF.le
  rw [div_mul_eq_mul_div,le_div_iff₀ hr]
  exact le_of_mul_le_mul_right (by linarith only [o,h2]) h0

/-- A rank-two plane on a graph has strictly positive projected area.
Here independence is stated as the lack of a scalar multiple, together
with a nonzero first vector. -/
theorem projected_area {x y : E} {a b : ℝ} (h₁ : a ≠ 0 ∨ x ≠ 0)
    (h₂ : ∀ c : ℝ, b ≠ c*a ∨ y ≠ c • x) :
    0 < ‖a • y - b • x‖^2 + area x y := by
  have h := area_nonneg x y
  by_contra! hneg
  have hv : a • y = b • x := by
    have hzero : ‖a • y - b • x‖^2 = 0 := by nlinarith [sq_nonneg ‖a • y - b • x‖]
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hzero))
  by_cases ha : a = 0
  · have hx := h₁.resolve_left (not_not.mpr ha)
    have hb : b = 0 := by
      rw [ha,zero_smul] at hv
      exact (smul_eq_zero.mp hv.symm).resolve_right hx
    let c := ⟪x,y⟫ / ⟪x,x⟫
    have hn : 0 < ⟪x,x⟫ := by
      rw [real_inner_self_eq_norm_sq]; exact sq_pos_of_pos (norm_pos_iff.mpr hx)
    have ho : ⟪x,y-c • x⟫ = 0 := by
      dsimp [c]; rw [inner_sub_right,real_inner_smul_right,div_mul_cancel₀ _ hn.ne',sub_self]
    have hh : area x (y-c • x) ≤ 0 := by
      rw [area_shear]
      linarith [sq_nonneg ‖a • y - b • x‖]
    rw [area,ho,zero_pow (by decide : 2 ≠ 0),sub_zero,
        real_inner_self_eq_norm_sq (y-c • x)] at hh
    have hy := (h₂ c).resolve_left (by simp [ha,hb])
    exact (not_lt_of_ge hh) (mul_pos hn (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hy))))
  · have hy := (h₂ (b/a)).resolve_left (not_not.mpr (div_mul_cancel₀ b ha).symm)
    apply hy
    rw [div_eq_inv_mul,mul_smul,← hv,inv_smul_smul₀ ha]

theorem mixed_nonneg (x y : E) (u v : V) : 0 ≤ mixed x y u v := by
  have h : ⟪x,y⟫ * ⟪u,v⟫ ≤ (‖x‖*‖y‖) * (‖u‖*‖v‖) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul (abs_real_inner_le_norm x y) (abs_real_inner_le_norm u v)
      (abs_nonneg _) (by positivity)
  simp only [mixed, real_inner_self_eq_norm_sq]
  nlinarith only [h, sq_nonneg (‖x‖*‖v‖-‖y‖*‖u‖)]

private theorem loss {A d m U P : ℝ}
    (_hA : max d 0 * m < A) (_hp : 0 ≤ P) (hu : 0 ≤ U) (hb : U ≤ m*P) :
    (A-max d 0*m)*P ≤ A*P - d*U := by
  have h := mul_le_mul_of_nonneg_left hb (le_max_right d 0)
  have hh := mul_le_mul_of_nonneg_right (le_max_left d 0) hu
  linarith only [h,hh]

/-- The full signed double-warped numerator on the graph. The inputs are
the two scalar losses in §3.2 and the bound on T. -/
theorem numerator (T : E →ₗ[ℝ] V) {F r F₁ r₁ F₂ r₂ : ℝ}
    (hF : 0 < F) (hr : 0 < r)
    (hb : ∀ x, ‖T x‖ ≤ (2*F/r)*‖x‖)
    (rad : 4 * F^2 * max r₂ 0 / r^3 < -F₂ / F)
    (ang : 8 * F * max (F₁*r₁) 0 / r^3 < (1-F₁^2) / F^2)
    (hs : |r₁| < 1) {a b : ℝ} {x y : E}
    (h₁ : a ≠ 0 ∨ x ≠ 0) (h₂ : ∀ c : ℝ, b ≠ c*a ∨ y ≠ c • x) :
    0 < -F₂/F * ‖a • y - b • x‖^2 - r₂/r * ‖a • T y - b • T x‖^2 +
      (1-F₁^2)/F^2 * area x y + (1-r₁^2)/r^2 * area (T x) (T y)
      - F₁*r₁/(F*r) * mixed x y (T x) (T y) := by
  have r0 : max (r₂/r) 0 * (2*F/r)^2 < -F₂/F := by
    rw [show max (r₂/r) 0 * (2*F/r)^2 = 4 * F^2 * max r₂ 0 / r^3 by
      rw [show max (r₂/r) 0 = max r₂ 0 / r from by simpa using max_div_div_right hr.le r₂ 0]; field_simp; ring]
    exact rad
  have a0 : max (F₁*r₁/(F*r)) 0 * (2*(2*F/r)^2) < (1-F₁^2)/F^2 := by
    rw [show max (F₁*r₁/(F*r)) 0 * (2*(2*F/r)^2) = 8 * F * max (F₁*r₁) 0 / r^3 by
      rw [show max (F₁*r₁/(F*r)) 0 = max (F₁*r₁) 0 / (F*r) from by simpa using max_div_div_right (mul_pos hF hr).le (F₁*r₁) 0]; field_simp; ring]
    exact ang
  have hn : 0 ≤ (1-r₁^2)/r^2 * area (T x) (T y) :=
    mul_nonneg (div_nonneg (by nlinarith [(abs_lt.mp hs).1, (abs_lt.mp hs).2])
      (sq_nonneg r)) (area_nonneg _ _)
  have pan := area_nonneg x y
  have prn := sq_nonneg ‖a • y - b • x‖
  have rloss := loss r0 prn (sq_nonneg _) (radial_le T hb x y a b)
  have aloss := loss a0 pan (mixed_nonneg _ _ _ _) (mixed_le T hb x y)
  have hpos := projected_area h₁ h₂
  rcases lt_or_eq_of_le prn with h | h
  · linarith only [hn, rloss, aloss, mul_pos (sub_pos.mpr r0) h,
      mul_nonneg (sub_pos.mpr a0).le pan]
  · have hh : 0 < area x y := by linarith
    linarith only [hn, rloss, aloss, mul_pos (sub_pos.mpr a0) hh,
      mul_nonneg (sub_pos.mpr r0).le prn]

#print axioms graph_bound
#print axioms numerator
end Diameter.Graph
