import Formal.SuspensionSeparated

/-!
# A Lipschitz image of an equatorial band

Reading the polar coordinates as an ordinary Euclidean vector takes the
closed band onto a set containing an open Euclidean annulus. Its Lipschitz
bound follows from the two lower bounds on polar cost, even when a trial
curve leaves the band.
-/
noncomputable section
open Real Set Filter Topology
open scoped RealInnerProductSpace
namespace Diameter.AngularProof
open MarkedDouble BandLimit
set_option maxHeartbeats 600000

variable {X E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {c γ : ℝ}

def read (j : X ≃ Double E π) (x : X) : E := level (j x) • dir (j x).val.2

def zone (j : X ≃ Double E π) (γ : ℝ) : Set X := {x | level (j x) ∈ band γ}

theorem reads (j : X ≃ Double E π) (hγ : 0 < γ) (_hγ' : γ < π/2) :
    {z : E | ‖z‖ ∈ Set.Ioo γ (π-γ)} ⊆ read j '' zone j γ := by
  intro z hz
  change ‖z‖ ∈ Ioo γ (π-γ) at hz
  have hr := hγ.trans hz.1
  have ht : 0 < π - ‖z‖ := by linarith [hz.2,hγ]
  let p : Double E π := ⟨(‖z‖,(π-‖z‖) • z),⟨hr.le,by dsimp; linarith⟩,
    by dsimp only; rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht,mul_comm]⟩
  obtain ⟨x,hx⟩ := j.surjective p
  refine ⟨x,?_,?_⟩
  · change level (j x) ∈ band γ
    rw [hx]
    exact ⟨hz.1.le,hz.2.le⟩
  rw [read,hx]
  change ‖z‖ • dir ((π-‖z‖) • z) = z
  rw [dir,norm_smul,Real.norm_eq_abs,abs_of_pos ht,smul_smul,smul_smul]
  have he : ‖z‖ * ((π-‖z‖) * ‖z‖)⁻¹ * (π-‖z‖) = 1 := by field_simp
  rw [he,one_smul]

theorem annulus_nonempty [Nontrivial E] (hγ : 0 < γ) (hγ' : γ < π/2) :
    (interior {z : E | ‖z‖ ∈ Set.Ioo γ (π-γ)}).Nonempty := by
  have ho : IsOpen {z : E | ‖z‖ ∈ Set.Ioo γ (π-γ)} := isOpen_Ioo.preimage continuous_norm
  rw [ho.interior_eq]
  obtain ⟨z,hz⟩ := exists_ne (0:E)
  refine ⟨(π/2) • dir z,?_⟩
  change ‖(π/2) • dir z‖ ∈ Ioo γ (π-γ)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (hγ.trans hγ'),norm_dir hz,mul_one]
  exact ⟨hγ',by linarith⟩

private theorem unit_bound (z : E) : ‖dir z‖ ≤ 1 := by
  by_cases hz : z = 0
  · simp [hz,dir]
  exact (norm_dir hz).le

theorem dir_bound (hc : 0 < c) (hγ : 0 < γ) {x y : Double E π}
    (hx : level x ∈ band (2*γ)) :
    ‖dir y.val.2 - dir x.val.2‖ ≤ (2/γ + 1/link c γ) * Suspension.D c x y := by
  have hl : 0 < link c γ := mul_pos hc (sin_pos_of_pos_of_lt_pi hγ (by linarith [hx.1,hx.2]))
  have hd := Suspension.nonneg c x y
  rw [add_mul]
  rcases min_le_iff.mp (Suspension.angular_le hc hγ hx y) with h|h
  · apply le_add_of_le_of_nonneg _ (by positivity)
    calc
      _ ≤ ‖dir y.val.2‖ + ‖dir x.val.2‖ := norm_sub_le _ _
      _ ≤ 2 := by linarith [unit_bound y.val.2,unit_bound x.val.2]
      _ = 2/γ * γ := (div_mul_cancel₀ _ hγ.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)
  · apply le_add_of_nonneg_of_le (by positivity)
    rw [one_div,← div_eq_inv_mul]
    exact (le_div_iff₀' hl).mpr h

private theorem basic_bound (j : X ≃ Double E π) (hγ : 0 < γ)
    {x y : X} (hy : y ∈ zone j γ) :
    dist (read j x) (read j y) ≤
    |level (j x) - level (j y)| + π * ‖dir (j y).val.2 - dir (j x).val.2‖ := by
  change level (j y) ∈ band γ at hy
  have hh : 0 ≤ level (j y) := hγ.le.trans hy.1
  have he : read j x - read j y =
      (level (j x) - level (j y)) • dir (j x).val.2 +
      level (j y) • (dir (j x).val.2 - dir (j y).val.2) := by
    simp only [read,sub_smul,smul_sub]
    abel
  rw [dist_eq_norm_sub,he]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hh,norm_sub_rev]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (unit_bound _))
    (mul_le_mul_of_nonneg_right (by linarith [hy.2]) (norm_nonneg _))

theorem lip_read [MetricSpace X] (j : X ≃ Double E π) {A B : ℝ}
    (hγ : 0 < γ) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hr : ∀ x ∈ zone j γ, ∀ y ∈ zone j γ, |level (j x) - level (j y)| ≤ A * dist x y)
    (hd : ∀ x ∈ zone j γ, ∀ y ∈ zone j γ,
      ‖dir (j y).val.2 - dir (j x).val.2‖ ≤ B * dist x y) :
    LipschitzOnWith ⟨A+π*B,by positivity⟩ (read j) (zone j γ) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  apply (basic_bound j hγ hy).trans
  change _ ≤ (A + π*B)*dist x y
  rw [add_mul,mul_assoc]
  exact add_le_add (hr x hx y hy) (mul_le_mul_of_nonneg_left (hd x hx y hy) pi_pos.le)

def annulusConst (c : ℝ) := 1 + π*(2/(π/8) + 1/link c (π/8))

theorem annulusConst_pos (hc : 0 < c) : 0 < annulusConst c := by
  have hl : 0 < link c (π/8) := mul_pos hc
    (sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos]))
  unfold annulusConst
  positivity

theorem read_dist (j : X ≃ Double E π) (hc : 0 < c) {x y : X}
    (hx : x ∈ zone j (π/4)) (hy : y ∈ zone j (π/4)) :
    dist (read j x) (read j y) ≤ annulusConst c * Suspension.D c (j x) (j y) := by
  have hx' : level (j x) ∈ band (2*(π/8)) := by
    rw [show 2*(π/8) = π/4 by ring]
    exact hx
  apply (basic_bound j (by positivity) hy).trans
  rw [annulusConst,add_mul,one_mul,mul_assoc]
  exact add_le_add (Suspension.angle_le c _ _)
    (mul_le_mul_of_nonneg_left (dir_bound hc (by positivity) hx') pi_pos.le)

#print axioms reads
#print axioms annulus_nonempty
#print axioms dir_bound
#print axioms read_dist
end Diameter.AngularProof
