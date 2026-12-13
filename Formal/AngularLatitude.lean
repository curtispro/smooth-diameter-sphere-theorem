import Formal.AngularPolar
import Formal.Marking
import Formal.TwistNorth

/-! # Every nonpolar point has coordinates in the original marking -/
noncomputable section
open Real Filter Topology Set Module
open scoped RealInnerProductSpace ContDiff
namespace Diameter.AngularPolar
open TwistMark TwistNorth Marking
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

theorem exists_polar {L : ℝ} (hL : π/2 < L) (x : Space) (hx : ‖x‖ = 1)
    (h₁ : x ≠ N) (h₂ : x ≠ -N) :
    ∃ ρ ∈ Set.Ioo 0 L, ∃ Z : Space, ‖Z‖ = 1 ∧ ⟪N,Z⟫ = 0 ∧
      x = -cos (marking L ρ) • N + sin (marking L ρ) • Z := by
  let a := ⟪x,N⟫
  have ha : -1 < a := by
    have h := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h₂))
    rw [norm_sub_sq_real,hx,norm_neg,TwistNorth.unit,inner_neg_right] at h
    unfold a
    linarith
  have hb : a < 1 := by
    have h := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h₁))
    rw [norm_sub_sq_real,hx,TwistNorth.unit] at h
    unfold a
    linarith
  let f : ℝ → ℝ := fun ρ => -cos (marking L ρ)
  have hf : Continuous f := (Real.continuous_cos.comp (marking_smooth L).continuous).neg
  have h₀ : f 0 < a := by simpa [f] using ha
  have hL' : a < f L := by simpa [f,marking_end hL] using hb
  obtain ⟨ρ,hρ,he⟩ := intermediate_value_Ioo
    (by linarith [Real.pi_pos] : 0 ≤ L) hf.continuousOn ⟨h₀,hL'⟩
  change -cos (marking L ρ) = a at he
  let s := sin (marking L ρ)
  have hs : s ^ 2 = 1 - a ^ 2 := by
    unfold s
    rw [← he,neg_sq]
    linarith [Real.sin_sq_add_cos_sq (marking L ρ)]
  have hne : s ≠ 0 := by
    intro hz
    rw [hz] at hs
    nlinarith
  let W := x - a • N
  have hw : ‖W‖^2 = s^2 := by
    rw [show W = _ from rfl,norm_sub_sq_real,hx,real_inner_smul_right,norm_smul,
      TwistNorth.unit,Real.norm_eq_abs,mul_one,sq_abs,hs]
    unfold a
    ring
  have hn : ‖W‖ = ‖s‖ := by
    rw [Real.norm_eq_abs]
    nlinarith only [hw,sq_abs s,norm_nonneg W,abs_nonneg s]
  have ht : ⟪N,W⟫ = 0 := by
    rw [show W = _ from rfl,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
      TwistNorth.unit,one_pow,mul_one,real_inner_comm x N]
    exact sub_self _
  refine ⟨ρ,hρ,s⁻¹ • W,?_,?_,?_⟩
  · rw [norm_smul,norm_inv,hn,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]
  · rw [real_inner_smul_right,ht,mul_zero]
  · rw [he,show sin (marking L ρ) = s from rfl,smul_inv_smul₀ hne]
    exact (add_sub_cancel _ _).symm

#print axioms exists_polar
end Diameter.AngularPolar
