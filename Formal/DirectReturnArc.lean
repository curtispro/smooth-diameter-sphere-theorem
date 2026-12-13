import Formal.DirectReturn

/-! # Arclength and the ordinary warping inequalities for the affine return -/
noncomputable section
open Real Filter Topology Set
open scoped ContDiff
namespace Diameter.DirectReturn
open Marking
variable {L ε A u ρ : ℝ} {f w : ℝ → ℝ}

def arc (L u x : ℝ) := (1-u)*x + u*marking L x

theorem arc_smooth (L u : ℝ) : ContDiff ℝ ∞ (arc L u) :=
  (contDiff_const.mul contDiff_id).add (contDiff_const.mul (marking_smooth L))

theorem arc_deriv (L u x : ℝ) : HasDerivAt (arc L u) (a L u x) x := by
  simpa only [a,arc,mul_one] using (((hasDerivAt_id' x).const_mul (1-u)).fun_add
    (((marking_smooth L).differentiable (by simp) x).hasDerivAt.const_mul u))

theorem arc_surj (hL : π/2 < L) (hu : u ∈ Icc (0:ℝ) 1) :
    Function.Surjective (arc L u) := by
  intro y
  rcases le_or_gt y 0 with h | h
  · refine ⟨y, ?_⟩
    rw [arc,marking_identity L (by linarith [Real.pi_pos])]
    ring
  rcases le_or_gt y (arc L u L) with h'|h'
  · obtain ⟨x,_,hx⟩ := intermediate_value_Icc (show 0 ≤ L by linarith [Real.pi_pos])
      (arc_smooth L u).continuous.continuousOn (show y ∈ Icc (arc L u 0) (arc L u L)
        from ⟨by simpa [arc] using h.le,h'⟩)
    exact ⟨x,hx⟩
  · have hp : 0 < 1-u+u*northSpeed L := by
      have hh := a_pos hL hu L
      simpa [a,(marking_derivative _ _).deriv,ψ_zero hL.le] using hh
    let d := (y-arc L u L)/(1-u+u*northSpeed L)
    have hd : 0 < d := div_pos (sub_pos.mpr h') hp
    have he : d*(1-u+u*northSpeed L) = y-arc L u L := div_mul_cancel₀ _ hp.ne'
    refine ⟨L+d,?_⟩
    rw [arc,marking_affine hL (by linarith)]
    rw [arc,marking_end hL] at he
    linarith only [he]

variable (hL : π/2 < L) (hu : u ∈ Icc (0:ℝ) 1)

def arcIso : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective (arc L u)
    (strictMono_of_deriv_pos (fun x => (arc_deriv L u x).deriv.symm ▸ a_pos hL hu x))
    (arc_surj hL hu)

def rev : ℝ → ℝ := (arcIso hL hu).symm

theorem rev_smooth : ContDiff ℝ ∞ (rev hL hu) :=
  (arcIso hL hu).toHomeomorph.contDiff_symm_deriv
    (fun x => (a_pos hL hu x).ne') (arc_deriv L u) (arc_smooth L u)

theorem rev_arc (x : ℝ) : rev hL hu (arc L u x) = x :=
  (arcIso hL hu).symm_apply_apply x

theorem arc_rev (y : ℝ) : arc L u (rev hL hu y) = y :=
  (arcIso hL hu).apply_symm_apply y

theorem rev_deriv (y : ℝ) : HasDerivAt (rev hL hu) (a L u (rev hL hu y))⁻¹ y := by
  have h := ((rev_smooth hL hu).differentiable (by simp) y).hasDerivAt
  have he := ((arc_deriv _ _ _).comp y h).unique
    ((hasDerivAt_id' y).congr_of_eventuallyEq (Eventually.of_forall (arc_rev hL hu)))
  apply h.congr_deriv
  apply mul_left_cancel₀ (a_pos hL hu (rev hL hu y)).ne'
  rw [mul_inv_cancel₀ (a_pos hL hu _).ne']
  exact he

def radius (f : ℝ → ℝ) : ℝ → ℝ := j L f u ∘ rev hL hu

theorem radius_smooth (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (radius hL hu f) :=
  (j_smooth L u hf).comp (rev_smooth hL hu)

theorem radius_deriv (hf : ContDiff ℝ ∞ f) (x : ℝ) :
    deriv (radius hL hu f) (arc L u x) * a L u x = deriv (j L f u) x := by
  have h := (radius_smooth hL hu hf).differentiable (by simp) (arc L u x)
  have he : radius hL hu f ∘ arc L u = j L f u := by ext y; simp [radius,rev_arc]
  exact (h.hasDerivAt.comp x (arc_deriv L u x)).unique
    (he.symm ▸ ((j_smooth L u hf).differentiable (by simp) x).hasDerivAt)

theorem radius_good (G : Splice.Good L ε A f w) (hl : π ≤ L)
    (h : ∀ x ∈ Icc (5*π/12) (π/2), 0 ≤ deriv f (L-x))
    (hρ : ρ ∈ Ioo 0 L) : Return.Interior (radius hL hu f) (arc L u ρ) := by
  have hp := a_pos hL hu ρ
  have hs := slope G hu hρ
  have hd := radius_deriv hL hu G.smoothF ρ
  refine ⟨by simpa [radius,rev_arc] using positive G hu hρ,?_,?_⟩
  · have ha := ((contDiff_infty_iff_deriv.mp (radius_smooth hL hu G.smoothF)).2.differentiable
      (by simp) (arc L u ρ)).hasDerivAt
    have hb := ((a_smooth L u).differentiable (by simp) ρ).hasDerivAt
    have he := ((ha.comp ρ (arc_deriv L u ρ)).fun_mul hb).deriv
    have hc := concave G hl h hu hρ
    have ht : (fun x => (deriv (radius hL hu f) ∘ arc L u) x * a L u x) = deriv (j L f u) :=
      funext (radius_deriv hL hu G.smoothF)
    rw [ht] at he
    rw [he,← hd] at hc
    simp only [Function.comp_apply] at hc
    apply neg_of_mul_neg_left _ (pow_pos hp 3).le
    linarith only [hc]
  · rw [← hd, abs_mul, abs_of_pos hp] at hs
    exact lt_of_mul_lt_mul_right (by simpa using hs : |deriv (radius hL hu f) (arc L u ρ)| * a L u ρ < 1*a L u ρ) hp.le

#print axioms radius_good
end Diameter.DirectReturn
