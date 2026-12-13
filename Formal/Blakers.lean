import Mathlib.Analysis.Normed.Algebra.QuaternionExponential
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# The quaternionic Blakers–Massey map

We work in the ambient real vector space of pairs of quaternions, with
the sphere defined by its equations. At a point with zero second component
the singular conjugation formula is replaced by a smooth exponential.
-/

open scoped Quaternion ContDiff Topology Classical
open NormedSpace

noncomputable section
namespace Diameter.Blakers

def sphere : Set (ℍ × ℍ) := {z | z.1.re = 0 ∧ ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 = 1}

/-- The unnormalized conjugator has the same effect as the unit conjugator. -/
def blakers (z : ℍ × ℍ) : ℍ :=
  if z.2 = 0 then -1 else z.2 * exp ℝ (Real.pi • z.1) * z.2⁻¹

theorem normalized_formula (p w : ℍ) (hw : w ≠ 0) :
    blakers (p, w) =
      (‖w‖⁻¹ • w) * exp ℝ (Real.pi • p) * (‖w‖⁻¹ • star w) := by
  simp only [blakers, if_neg hw, Quaternion.inv_def, Quaternion.normSq_eq_norm_mul_self,
    Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, mul_inv_rev]

theorem norm_blakers {z : ℍ × ℍ} (hz : z.1.re = 0) : ‖blakers z‖ = 1 := by
  unfold blakers
  split
  · simp
  next hw =>
    simp [norm_mul, norm_inv, Quaternion.norm_exp, Quaternion.re_smul, hz,
      norm_ne_zero_iff.mpr hw]

theorem at_poles (w : ℍ) (hw : w ≠ 0) : blakers (0, w) = 1 := by
  simp [blakers, hw]

/-- Simultaneous conjugation of both arguments induces the same conjugation
on the result. This holds for any nonzero quaternion. -/
theorem equivariant (q p w : ℍ) (hq : q ≠ 0) :
    blakers (q * p * q⁻¹, q * w * q⁻¹) = q * blakers (p, w) * q⁻¹ := by
  by_cases hw : w = 0
  · simp [hw, blakers, hq]
  have hn : q * w * q⁻¹ ≠ 0 := mul_ne_zero (mul_ne_zero hq hw) (inv_ne_zero hq)
  have he : exp ℝ (Real.pi • (q * p * q⁻¹)) = q * exp ℝ (Real.pi • p) * q⁻¹ := by
    rw [← exp_conj q _ hq, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
  simp only [blakers, if_neg hn, if_neg hw, he]
  simp [mul_assoc, hq]

/-- A half turn in a unit imaginary direction exponentiates to minus one. -/
theorem exp_half_turn (p : ℍ) (him : p.re = 0) (hp : p ≠ 0) :
    exp ℝ ((Real.pi / ‖p‖) • p) = -1 := by
  have hp' := norm_pos_iff.mpr hp
  have hn : ‖(Real.pi / ‖p‖) • p‖ = Real.pi := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos Real.pi_pos hp'),
      div_mul_cancel₀ _ hp'.ne']
  rw [Quaternion.exp_of_re_eq_zero _ (by simp [Quaternion.re_smul, him]), hn]
  simp

/-- The scalar multiplying the polynomial `w * p * star w` in the regular chart. -/
def coefficient (p : ℍ) : ℝ := -Real.pi / (‖p‖ * (1 + ‖p‖))

theorem split_angle {p w : ℍ} (hp : p ≠ 0) (h : ‖p‖ ^ 2 + ‖w‖ ^ 2 = 1) :
    Real.pi / ‖p‖ + coefficient p * Quaternion.normSq w = Real.pi := by
  have h₁ := norm_pos_iff.mpr hp
  have h₂ : 0 < 1 + ‖p‖ := by linarith
  rw [coefficient, Quaternion.normSq_eq_norm_mul_self, ← sq,
    show ‖w‖ ^ 2 = 1 - ‖p‖ ^ 2 by linarith]
  field_simp
  ring

/-- Ambient formula which stays regular across `w = 0` wherever `p ≠ 0`. -/
def regular (z : ℍ × ℍ) : ℍ :=
  -exp ℝ (coefficient z.1 • (z.2 * z.1 * star z.2))

theorem regular_formula {z : ℍ × ℍ} (hz : z ∈ sphere) (hp : z.1 ≠ 0) :
    blakers z = regular z := by
  rcases z with ⟨p, w⟩
  change p ≠ 0 at hp
  by_cases hw : w = 0
  · simp [blakers, regular, hw]
  have he : exp ℝ (Real.pi • p) =
      -exp ℝ ((coefficient p * Quaternion.normSq w) • p) := by
    have hangle := split_angle hp hz.2
    have hsum : (Real.pi / ‖p‖) • p + (coefficient p * Quaternion.normSq w) • p =
        Real.pi • p := by rw [← add_smul, hangle]
    rw [← hsum, exp_add_of_commute (((Commute.refl p).smul_left _).smul_right _),
      exp_half_turn p hz.1 hp, neg_one_mul]
  have hprod : w * ((coefficient p * Quaternion.normSq w) • p) * w⁻¹ =
      coefficient p • (w * p * star w) := by
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, Quaternion.inv_def,
      Algebra.mul_smul_comm, smul_smul,
      mul_inv_cancel_right₀ (Quaternion.normSq_ne_zero.mpr hw)]
  simp only [blakers, regular, if_neg hw, he, mul_neg, neg_mul, ← exp_conj w _ hw, hprod]

theorem smooth_star : ContDiff ℝ ∞ (star : ℍ → ℍ) := by
  letI : StarModule ℝ ℍ := ⟨fun r z => by rw [Quaternion.star_smul, star_trivial r]⟩
  exact (starL' ℝ (A := ℍ)).contDiff

theorem smooth_exp : ContDiff ℝ ∞ (exp ℝ : ℍ → ℍ) :=
  contDiff_iff_contDiffAt.mpr fun p => (exp_analytic p).contDiffAt

theorem smooth_coefficient {p : ℍ} (hp : p ≠ 0) : ContDiffAt ℝ ∞ coefficient p := by
  have hn : ContDiffAt ℝ ∞ (fun x : ℍ => ‖x‖) p :=
    contDiffAt_id.norm ℝ hp
  have hp' := norm_pos_iff.mpr hp
  exact contDiffAt_const.div (hn.mul (contDiffAt_const.add hn))
    (mul_pos hp' (show 0 < 1 + ‖p‖ by linarith)).ne'

theorem smooth_regular {z : ℍ × ℍ} (hp : z.1 ≠ 0) : ContDiffAt ℝ ∞ regular z := by
  have hc := (smooth_coefficient hp).comp z contDiff_fst.contDiffAt
  have hstar := (smooth_star.comp (contDiff_snd (E := ℍ))).contDiffAt (x := z)
  have hm := (contDiff_snd.contDiffAt.mul contDiff_fst.contDiffAt).mul hstar
  exact (smooth_exp.contDiffAt.comp z (hc.smul hm)).neg

def ordinary (z : ℍ × ℍ) : ℍ := z.2 * exp ℝ (Real.pi • z.1) * z.2⁻¹

theorem smooth_ordinary {z : ℍ × ℍ} (hw : z.2 ≠ 0) : ContDiffAt ℝ ∞ ordinary z := by
  have hn : ContDiffAt ℝ ∞ (fun y : ℍ × ℍ => ‖y.2‖) z :=
    contDiff_snd.contDiffAt.norm ℝ hw
  have hi : ContDiffAt ℝ ∞ (fun y : ℍ × ℍ => y.2⁻¹) z := by
    simp only [Quaternion.inv_def, Quaternion.normSq_eq_norm_mul_self]
    exact ((hn.mul hn).inv (mul_ne_zero (norm_ne_zero_iff.mpr hw) (norm_ne_zero_iff.mpr hw))).smul
      (smooth_star.comp contDiff_snd).contDiffAt
  exact (contDiff_snd.contDiffAt.mul
    (smooth_exp.comp (contDiff_const.smul contDiff_fst)).contDiffAt).mul hi

/-- Each point of the sphere has an ambient smooth extension of the map locally. -/
theorem local_extension {z : ℍ × ℍ} (hz : z ∈ sphere) :
    ∃ F : ℍ × ℍ → ℍ, ContDiffAt ℝ ∞ F z ∧ blakers =ᶠ[𝓝[sphere] z] F := by
  by_cases hw : z.2 = 0
  · have hp : z.1 ≠ 0 := by
      intro h
      have := hz.2
      simp [h, hw] at this
    refine ⟨regular, smooth_regular hp, ?_⟩
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (continuous_fst.continuousAt.eventually_ne hp)] with y hy hyp
    exact regular_formula hy hyp
  · refine ⟨ordinary, smooth_ordinary hw, ?_⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      (continuous_snd.continuousAt.eventually_ne hw)] with y hy
    exact if_neg hy

theorem smooth_blakers : ContDiffOn ℝ ∞ blakers sphere := by
  intro z hz
  obtain ⟨F, hF, hEq⟩ := local_extension hz
  exact hF.contDiffWithinAt.congr_of_eventuallyEq_of_mem hEq hz

/-! ## The concrete smooth attaching maps -/

/-- For a unit quaternion this polynomial action is simultaneous conjugation. -/
def act (q : ℍ) (z : ℍ × ℍ) : ℍ × ℍ :=
  (q * z.1 * star q, q * z.2 * star q)

theorem inv_unit {q : ℍ} (hq : ‖q‖ = 1) : q⁻¹ = star q := by
  simp [Quaternion.inv_def, Quaternion.normSq_eq_norm_mul_self, hq]

theorem act_preserves {q : ℍ} (hq : ‖q‖ = 1) {z : ℍ × ℍ} (hz : z ∈ sphere) :
    act q z ∈ sphere := by
  constructor
  · apply Quaternion.star_eq_neg.mp
    simp [act, star_mul, Quaternion.star_eq_neg.mpr hz.1, mul_assoc]
  · simpa [act, norm_mul, Quaternion.norm_star, hq] using hz.2

theorem act_cancel {q : ℍ} (hq : ‖q‖ = 1) (z : ℍ × ℍ) :
    act (star q) (act q z) = z := by
  have hn : q ≠ 0 := norm_ne_zero_iff.mp (by rw [hq]; exact one_ne_zero)
  simp only [act, star_star]
  simp only [← inv_unit hq]
  simp [mul_assoc, hn]

theorem value_act {q : ℍ} (hq : ‖q‖ = 1) (z : ℍ × ℍ) :
    blakers (act q z) = q * blakers z * star q := by
  have hn : q ≠ 0 := norm_ne_zero_iff.mp (by rw [hq]; exact one_ne_zero)
  simpa only [act, inv_unit hq] using equivariant q z.1 z.2 hn

def attach (z : ℍ × ℍ) : ℍ × ℍ := act (star (blakers z)) z
def reverseAttach (z : ℍ × ℍ) : ℍ × ℍ := act (blakers z) z

theorem twist_maps :
    Set.MapsTo attach sphere sphere ∧ Set.MapsTo reverseAttach sphere sphere := by
  constructor
  · intro z hz
    exact act_preserves ((Quaternion.norm_star _).trans (norm_blakers hz.1)) hz
  · intro z hz
    exact act_preserves (norm_blakers hz.1) hz

theorem twist_inverse {z : ℍ × ℍ} (hz : z ∈ sphere) :
    reverseAttach (attach z) = z ∧ attach (reverseAttach z) = z := by
  have h := norm_blakers hz.1
  have hs := (Quaternion.norm_star _).trans h
  have hn : blakers z ≠ 0 := norm_ne_zero_iff.mp (by rw [h]; exact one_ne_zero)
  constructor
  · have hv : blakers (attach z) = blakers z := by
      rw [attach, value_act hs, star_star, ← inv_unit h, inv_mul_cancel₀ hn, one_mul]
    rw [reverseAttach, hv, attach]
    simpa only [star_star] using act_cancel hs z
  · have hv : blakers (reverseAttach z) = blakers z := by
      rw [reverseAttach, value_act h, ← inv_unit h, mul_inv_cancel_right₀ hn]
    rw [attach, hv, reverseAttach]
    exact act_cancel h z

/-- Applied to a smooth map `f` from a parameter domain into the sphere,
the forward and inverse action formulas are jointly smooth. -/
theorem smooth_action {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {f : E → ℍ × ℍ} {c : E → ℍ}
    (hf : ContDiffOn ℝ ∞ f s) (hc : ContDiffOn ℝ ∞ c s) :
    ContDiffOn ℝ ∞ (fun x => act (c x) (f x)) s := by
  have hstar := smooth_star.comp_contDiffOn hc
  exact ((hc.mul (contDiff_fst.comp_contDiffOn hf)).mul hstar).prodMk
    ((hc.mul (contDiff_snd.comp_contDiffOn hf)).mul hstar)

theorem smooth_twist :
    ContDiffOn ℝ ∞ attach sphere ∧ ContDiffOn ℝ ∞ reverseAttach sphere := by
  exact ⟨smooth_action contDiffOn_id (smooth_star.comp_contDiffOn smooth_blakers),
    smooth_action contDiffOn_id smooth_blakers⟩

/-- This also applies when the first input is a latitude compression depending
on a time parameter, once its smoothness and range have been checked. -/
theorem smooth_compressed_twists {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {f y : E → ℍ × ℍ} (hf : ContDiffOn ℝ ∞ f s)
    (hfs : Set.MapsTo f s sphere) (hy : ContDiffOn ℝ ∞ y s) :
    ContDiffOn ℝ ∞ (fun x => act (star (blakers (f x))) (y x)) s ∧
    ContDiffOn ℝ ∞ (fun x => act (blakers (f x)) (y x)) s := by
  have hc := smooth_blakers.comp hf hfs
  exact ⟨smooth_action hy (smooth_star.comp_contDiffOn hc), smooth_action hy hc⟩

#print axioms norm_blakers
#print axioms equivariant
#print axioms regular_formula
#print axioms smooth_blakers
#print axioms twist_inverse
#print axioms smooth_twist
#print axioms smooth_compressed_twists

end Diameter.Blakers
