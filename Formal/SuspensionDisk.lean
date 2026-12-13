import Formal.SuspensionSeparated
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A single Lipschitz parametrization of the spherical suspension

From a Euclidean open ball use norm as angle and direction as label.
When the chord avoids zero it gives a polar arc after a smooth, monotone
change of time. Its Euclidean speed dominates the suspension speed up to
a fixed factor. For a long chord or an exterior endpoint use the pole
routes instead. The map sends the entire complement of the open ball
to the same tip.
-/
noncomputable section
open Real Set Filter Topology
open scoped RealInnerProductSpace ContDiff
namespace Diameter.Suspension
open MarkedDouble BandLimit
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem velocity_sq (a : Arc E) (t : ℝ) :
    ‖deriv (fun s => a.θ s • a.Y s) t‖ ^ 2 =
      (deriv a.θ t)^2 + (a.θ t * ‖deriv a.Y t‖)^2 := by
  have hu := (a.labelC.differentiable le_rfl t).hasDerivAt
  have hv := (a.thetaC.differentiable le_rfl t).hasDerivAt
  have he : (fun _ => (1:ℝ)) =ᶠ[𝓝 t] fun s => ‖a.Y s‖ ^ 2 :=
    Eventually.of_forall fun s => by simp only [a.unit,one_pow]
  have ht := (hu.norm_sq.congr_of_eventuallyEq he).unique (hasDerivAt_const _ _)
  have ho : ⟪deriv a.Y t,a.Y t⟫ = 0 := by
    rw [real_inner_comm]
    linarith only [ht]
  rw [(hv.fun_smul hu).deriv,norm_add_sq_real,real_inner_smul_left,
    real_inner_smul_right,ho,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    a.unit,mul_pow,mul_pow,sq_abs,sq_abs]
  ring

theorem velocity_bound (a : Arc E) (c t : ℝ) :
    polarSpeed a.θ a.Y c t ≤ (3+|c|) * ‖deriv (fun s => a.θ s • a.Y s) t‖ := by
  have hs := (a.inside t).1
  have hp := (sin_pos_of_pos_of_lt_pi hs (a.inside t).2).le
  have h : link |c| (a.θ t) ≤ (3+|c|)*a.θ t :=
    mul_le_mul (by linarith : |c| ≤ 3+|c|) (Real.sin_le hs.le) hp (by positivity)
  have hv := speed_compare (deriv a.θ t) ‖deriv a.Y t‖ (by positivity : 0 < 3+|c|)
    (by norm_num : (0:ℝ) ≤ 1) (mul_nonneg (abs_nonneg c) hp)
    (by linarith [abs_nonneg c] : (1:ℝ) ≤ (3+|c|)*1) h
  have he : speed 1 (a.θ t) (deriv a.θ t) ‖deriv a.Y t‖ =
      ‖deriv (fun s => a.θ s • a.Y s) t‖ := by
    rw [speed,one_mul,← velocity_sq a t,Real.sqrt_sq (norm_nonneg _)]
  rw [he] at hv
  simpa only [polarSpeed,speed,link,mul_pow,sq_abs] using hv

def chord (x y : E) (t : ℝ) := x + smoothTransition t • (y-x)

theorem chord_d (x y : E) (t : ℝ) :
    HasDerivAt (chord x y) (deriv smoothTransition t • (y-x)) t :=
  (((smoothTransition.contDiff (n := 1)).differentiable le_rfl t).hasDerivAt.smul_const
    (y-x)).const_add x

theorem cost_of_chord (c : ℝ) (a : Arc E) (x y : E)
    (he : (fun t => a.θ t • a.Y t) = chord x y) :
    cost c a ≤ (3+|c|) * ‖y-x‖ := by
  have h : ContDiff ℝ 1 smoothTransition := smoothTransition.contDiff
  have h₁ : (∫ t in (0:ℝ)..1, deriv smoothTransition t) = 1 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => (h.differentiable le_rfl t).hasDerivAt)
      (h.continuous_deriv_one.intervalIntegrable _ _)]
    rw [smoothTransition.one_of_one_le le_rfl,smoothTransition.zero_of_nonpos le_rfl,sub_zero]
  have h₂ : (3+|c|) * ‖y-x‖ =
      ∫ t in (0:ℝ)..1, (3+|c|) * (deriv smoothTransition t * ‖y-x‖) := by
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_mul_const,h₁,one_mul]
  rw [h₂]
  apply intervalIntegral.integral_mono_on zero_le_one
    ((polarSpeed_cont a.thetaC a.labelC c).intervalIntegrable _ _)
    ((continuous_const.mul (h.continuous_deriv_one.mul continuous_const)).intervalIntegrable _ _)
  intro t _
  have ht := velocity_bound a c t
  rw [he,(chord_d x y t).deriv,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (smoothTransition.monotone.deriv_nonneg)] at ht
  exact ht

variable {x y : E}

theorem chord_inside (hx : ‖x‖ < π) (hy : ‖y‖ < π) (hd : ‖y-x‖ < ‖x‖)
    (t : ℝ) : ‖chord x y t‖ ∈ Ioo 0 π := by
  have h₀ := smoothTransition.nonneg t
  have h₁ := smoothTransition.le_one t
  constructor
  · have h₂ : ‖smoothTransition t • (y-x)‖ < ‖x‖ := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg h₀]
      exact (mul_le_of_le_one_left (norm_nonneg _) h₁).trans_lt hd
    have h₃ := norm_sub_le (chord x y t) (smoothTransition t • (y-x))
    rw [chord,add_sub_cancel_right] at h₃
    unfold chord
    linarith
  · have he : chord x y t = (1-smoothTransition t) • x + smoothTransition t • y := by
      unfold chord
      module
    rw [he]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr h₁),abs_of_nonneg h₀]
    rcases h₁.eq_or_lt with h|h
    · simpa [h] using hy
    linarith only [mul_lt_mul_of_pos_left hx (sub_pos.mpr h),mul_le_mul_of_nonneg_left hy.le h₀]

theorem chord_arc (hx : ‖x‖ < π) (hy : ‖y‖ < π) (hd : ‖y-x‖ < ‖x‖) :
    ∃ a : Arc E, (fun t => a.θ t • a.Y t) = chord x y ∧
      atAngle a 0 = disk pi_pos x ∧ atAngle a 1 = disk pi_pos y := by
  have hn (t : ℝ) := norm_pos_iff.mp (chord_inside hx hy hd t).1
  have h : ContDiff ℝ 1 (chord x y) :=
    contDiff_const.add (smoothTransition.contDiff.smul contDiff_const)
  have ht : ContDiff ℝ 1 (fun t => ‖chord x y t‖) := h.norm ℝ hn
  let a : Arc E := {
    θ := fun t => ‖chord x y t‖
    Y := fun t => dir (chord x y t)
    thetaC := ht
    labelC := (ht.inv (fun t => norm_ne_zero_iff.mpr (hn t))).smul h
    inside := chord_inside hx hy hd
    unit := fun t => norm_dir (hn t) }
  have H (t : ℝ) : a.θ t • a.Y t = chord x y t :=
    smul_inv_smul₀ (norm_ne_zero_iff.mpr (hn t)) _
  have e (t : ℝ) : atAngle a t = disk pi_pos (chord x y t) := by
    apply Subtype.ext
    rw [disk_val pi_pos (chord_inside hx hy hd t).2]
    change (a.θ t,(a.θ t * (π-a.θ t)) • a.Y t) = (a.θ t,(π-a.θ t) • chord x y t)
    rw [mul_comm, mul_smul,H]
  refine ⟨a,funext H,?_,?_⟩
  · rw [e]
    simp [chord,smoothTransition.zero_of_nonpos]
  · rw [e]
    simp [chord,smoothTransition.one_of_one_le]

theorem disk_bound (c : ℝ) (x y : E) :
    D c (disk pi_pos x) (disk pi_pos y) ≤ (3+|c|) * ‖y-x‖ := by
  have h₀ := norm_nonneg (y-x)
  have h₁ := mul_nonneg (abs_nonneg c) h₀
  have h₂ := abs_le.mp (abs_norm_sub_norm_le y x)
  have hn : D c (disk pi_pos x) (disk pi_pos y) ≤ min ‖x‖ π + min ‖y‖ π :=
    le_north _ _ _
  have hs : D c (disk pi_pos x) (disk pi_pos y) ≤
      (π-min ‖x‖ π) + (π-min ‖y‖ π) := le_south _ _ _
  rcases lt_or_ge ‖x‖ π with hx|hx <;> rcases lt_or_ge ‖y‖ π with hy|hy
  · rcases lt_or_ge ‖y-x‖ ‖x‖ with hd|hd
    · obtain ⟨a,he,hx',hy'⟩ := chord_arc hx hy hd
      rw [← hx',← hy']
      exact (le_cost c a).trans (cost_of_chord c a x y he)
    · rw [min_eq_left hx.le,min_eq_left hy.le] at hn
      linarith only [hn,h₁,h₂.2,hd]
  · rw [min_eq_left hx.le,min_eq_right hy] at hs
    linarith only [hs,h₀,h₁,h₂.2,hy]
  · rw [min_eq_right hx,min_eq_left hy.le] at hs
    linarith only [hs,h₀,h₁,h₂.1,hx]
  · rw [min_eq_right hx,min_eq_right hy] at hs
    linarith only [hs,h₀,h₁]

theorem disk_surj [Nontrivial E] : Function.Surjective (disk pi_pos : E → Double E π) := by
  intro p
  obtain ⟨⟨t,y⟩,rfl⟩ := collapse_surjective π p
  refine ⟨t.val • y.val,?_⟩
  apply Subtype.ext
  simp only [disk,collapse,norm_smul,Real.norm_eq_abs,abs_of_nonneg t.property.1,
    unit_norm,mul_one,min_eq_left t.property.2,smul_smul,mul_comm (π-t.val) t.val]

#print axioms cost_of_chord
#print axioms chord_arc
#print axioms disk_bound
#print axioms disk_surj
end Diameter.Suspension
