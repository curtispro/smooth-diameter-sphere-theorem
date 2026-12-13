import Formal.GlobalProfiles

/-!
# Simultaneous return of meridian and angular coefficients

Use ρ measured from the southern pole. Interpolate the radial line element
and the angular radius. The arclength second derivative has numerator
j''a−j'a'. The only term whose sign is not immediate is supported in
the transition interval of the marking. There both the angular cosine
and the original profile's derivative in northern arclength are nonnegative.
-/

noncomputable section
open Real Filter Topology
open scoped ContDiff
namespace Diameter.DirectReturn
open Marking

variable {L ε A u ρ : ℝ} {f w : ℝ → ℝ}

def a (L u ρ : ℝ) := (1-u) + u * deriv (marking L) ρ
def j (L : ℝ) (f : ℝ → ℝ) (u ρ : ℝ) := (1-u)*f (L-ρ) + u*sin (marking L ρ)

theorem a_smooth (L u : ℝ) : ContDiff ℝ ∞ (a L u) :=
  contDiff_const.add (contDiff_const.mul (contDiff_infty_iff_deriv.mp (marking_smooth L)).2)

theorem j_smooth (L u : ℝ) (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (j L f u) := by
  unfold j
  have h := marking_smooth L
  fun_prop

theorem marking_d2 (L ρ : ℝ) :
    deriv (deriv (marking L)) ρ = (1 - northSpeed L) * deriv ψ ρ := by
  have hd : deriv (marking L) = fun x => ψ x + northSpeed L * (1 - ψ x) :=
    funext fun x => (marking_derivative L x).deriv
  have hx := (ψ_smooth.differentiable (by simp) ρ).hasDerivAt
  rw [hd, (hx.fun_add ((hx.const_sub 1).const_mul (northSpeed L))).deriv]
  ring

theorem marking_concave (hL : π ≤ L) (ρ : ℝ) : deriv (deriv (marking L)) ρ ≤ 0 := by
  have hl : northSpeed L ≤ 1 := by
    rw [northSpeed, div_le_iff₀ (by linarith [primitive_upper,Real.pi_pos] :
      0 < L - primitive (π/2)), one_mul]
    linarith
  have hm : Antitone ψ := by
    intro x y h
    exact sub_le_sub_left (North.cutoff_mono
      (div_le_div_of_nonneg_right (show x - π/3 ≤ y - π/3 by linarith) (by positivity))) _
  rw [marking_d2]
  exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hl) hm.deriv_nonpos

theorem marking_off (L : ℝ) (h : ρ ∉ Set.Icc (5*π/12) (π/2)) :
    deriv (deriv (marking L)) ρ = 0 := by
  rw [marking_d2]
  suffices deriv ψ ρ = 0 by rw [this,mul_zero]
  by_cases hl : ρ < 5*π/12
  · have he : ψ =ᶠ[𝓝 ρ] (fun _ => (1:ℝ)) :=
      (gt_mem_nhds hl).mono fun _ hq => ψ_one (le_of_lt hq)
    rw [he.deriv_eq,deriv_const']
  · have hr : π/2 < ρ := lt_of_not_ge fun hq => h ⟨le_of_not_gt hl,hq⟩
    have he : ψ =ᶠ[𝓝 ρ] (fun _ => (0:ℝ)) :=
      (lt_mem_nhds hr).mono fun _ hq => ψ_zero (le_of_lt hq)
    rw [he.deriv_eq,deriv_const']

theorem marking_range (hL : π/2 < L) (hr : ρ ∈ Set.Ioo 0 L) :
    marking L ρ ∈ Set.Ioo 0 π := by
  have hm : StrictMono (marking L) := strictMono_of_deriv_pos (marking_deriv_pos hL)
  exact ⟨(marking_zero L).symm.trans_lt (hm hr.1),(hm hr.2).trans_eq (marking_end hL)⟩

theorem marking_le (hL : π ≤ L) (hr : 0 ≤ ρ) : marking L ρ ≤ ρ := by
  have hl : northSpeed L ≤ 1 := by
    rw [northSpeed, div_le_iff₀ (by linarith [primitive_upper,Real.pi_pos] :
      0 < L - primitive (π/2)), one_mul]
    linarith
  have hp : primitive ρ ≤ ρ := by
    calc
      _ ≤ ∫ _ in (0 : ℝ)..ρ, (1 : ℝ) :=
        intervalIntegral.integral_mono_on hr
          (ψ_smooth.continuous.intervalIntegrable _ _) intervalIntegrable_const
          (fun v _ => (ψ_range v).2)
      _ = _ := by simp
  unfold marking
  linarith [mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr hp)]

theorem sign (hL : π ≤ L)
    (h : ∀ x ∈ Set.Icc (5*π/12) (π/2), 0 ≤ deriv f (L-x)) (ρ : ℝ) :
    deriv (deriv (marking L)) ρ * (cos (marking L ρ) + deriv f (L-ρ)) ≤ 0 := by
  by_cases ht : ρ ∈ Set.Icc (5*π/12) (π/2)
  · have hp := Real.pi_pos
    have hl : π/2 < L := by linarith
    have hρ : ρ ∈ Set.Ioo 0 L := ⟨by linarith [ht.1],ht.2.trans_lt hl⟩
    have hc : 0 ≤ cos (marking L ρ) := Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [(marking_range hl hρ).1],(marking_le hL hρ.1.le).trans ht.2⟩
    exact mul_nonpos_of_nonpos_of_nonneg (marking_concave hL ρ) (add_nonneg hc (h ρ ht))
  · rw [marking_off L ht, zero_mul]

theorem da (L u ρ : ℝ) : deriv (a L u) ρ = u * deriv (deriv (marking L)) ρ := by
  have hs := (contDiff_infty_iff_deriv.mp (marking_smooth L)).2
  exact (((hs.differentiable (by simp) ρ).hasDerivAt.const_mul u).const_add (1-u)).deriv

theorem dj (L : ℝ) (hf : ContDiff ℝ ∞ f) (u ρ : ℝ) : deriv (j L f u) ρ =
    (1-u) * (-deriv f (L-ρ)) + u * (cos (marking L ρ) * deriv (marking L) ρ) := by
  have hh := (hf.differentiable (by simp) (L-ρ)).hasDerivAt
  have h₁ := (hh.comp ρ ((hasDerivAt_id' ρ).const_sub L)).const_mul (1-u)
  have h₂ := ((marking_smooth L).differentiable (by simp) ρ).hasDerivAt.sin.const_mul u
  simpa [j,Function.comp_def] using (h₁.fun_add h₂).deriv

theorem ddj (L : ℝ) (hf : ContDiff ℝ ∞ f) (u ρ : ℝ) : deriv (deriv (j L f u)) ρ =
    (1-u) * deriv (deriv f) (L-ρ) + u * (cos (marking L ρ) * deriv (deriv (marking L)) ρ -
      sin (marking L ρ) * (deriv (marking L) ρ)^2) := by
  have hh := ((contDiff_infty_iff_deriv.mp hf).2.differentiable (by simp) (L-ρ)).hasDerivAt
  have h₁ := (hh.comp ρ ((hasDerivAt_id' ρ).const_sub L)).fun_neg.const_mul (1-u)
  have hs := (contDiff_infty_iff_deriv.mp (marking_smooth L)).2
  have h₂ := (((marking_smooth L).differentiable (by simp) ρ).hasDerivAt.cos.fun_mul
    (hs.differentiable (by simp) ρ).hasDerivAt).const_mul u
  rw [show deriv (j L f u) = _ from funext (dj L hf u)]
  apply HasDerivAt.deriv
  exact (h₁.fun_add h₂).congr_deriv (by ring)

private theorem strict {l r x y : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1)
    (hl : l < x) (hr : r < y) :
    (1-u)*l + u*r < (1-u)*x + u*y := by
  rcases hu.2.eq_or_lt with h|h
  · simpa [h] using hr
  exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hl (sub_pos.mpr h))
    (mul_le_mul_of_nonneg_left hr.le hu.1)

theorem a_pos (hL : π/2 < L) (hu : u ∈ Set.Icc (0:ℝ) 1) (ρ : ℝ) : 0 < a L u ρ := by
  simpa only [a,mul_zero,mul_one,zero_add] using strict hu zero_lt_one (marking_deriv_pos hL ρ)

theorem positive (G : Splice.Good L ε A f w) (hu : u ∈ Set.Icc (0:ℝ) 1)
    (hρ : ρ ∈ Set.Ioo 0 L) : 0 < j L f u ρ := by
  have hf := (G.interior (L-ρ) ⟨sub_pos.mpr hρ.2,sub_lt_self L hρ.1⟩).1
  have ht := marking_range G.room hρ
  simpa only [j,mul_zero,zero_add] using strict hu hf (sin_pos_of_pos_of_lt_pi ht.1 ht.2)

theorem slope (G : Splice.Good L ε A f w) (hu : u ∈ Set.Icc (0:ℝ) 1)
    (hρ : ρ ∈ Set.Ioo 0 L) : |deriv (j L f u) ρ| < a L u ρ := by
  have hd := (G.interior (L-ρ) ⟨sub_pos.mpr hρ.2,sub_lt_self L hρ.1⟩).2.2
  have ht := marking_range G.room hρ
  have hm := marking_deriv_pos G.room ρ
  have hs := sin_pos_of_pos_of_lt_pi ht.1 ht.2
  have hw : cos (marking L ρ) ^ 2 < 1 := by
    linarith [sin_sq_add_cos_sq (marking L ρ),sq_pos_of_pos hs]
  have hc : |cos (marking L ρ)| < 1 := abs_lt.mpr ⟨by nlinarith,by nlinarith⟩
  have he : |cos (marking L ρ) * deriv (marking L) ρ| < deriv (marking L) ρ := by
    rw [abs_mul,abs_of_pos hm]
    exact (mul_lt_mul_of_pos_right hc hm).trans_eq (one_mul _)
  rw [dj L G.smoothF]
  apply lt_of_le_of_lt (abs_add_le _ _)
  rw [abs_mul _ (-deriv f (L-ρ)),abs_neg,abs_of_nonneg (sub_nonneg.mpr hu.2),
    abs_mul u, abs_of_nonneg hu.1]
  simpa only [a,mul_one] using strict hu hd he

/-- Exact arclength curvature numerator. There is one mixed term. -/
theorem numerator (L : ℝ) (hf : ContDiff ℝ ∞ f) (u ρ : ℝ) :
    deriv (deriv (j L f u)) ρ * a L u ρ - deriv (j L f u) ρ * deriv (a L u) ρ =
      a L u ρ * ((1-u) * deriv (deriv f) (L-ρ) +
        u * (-(sin (marking L ρ)) * (deriv (marking L) ρ)^2)) +
      ((1-u)*u) * (deriv (deriv (marking L)) ρ * (cos (marking L ρ) + deriv f (L-ρ))) := by
  rw [ddj L hf,dj L hf,da]
  unfold a
  ring

theorem concave (G : Splice.Good L ε A f w) (hL : π ≤ L)
    (h : ∀ x ∈ Set.Icc (5*π/12) (π/2), 0 ≤ deriv f (L-x))
    (hu : u ∈ Set.Icc (0:ℝ) 1) (hρ : ρ ∈ Set.Ioo 0 L) :
    deriv (deriv (j L f u)) ρ * a L u ρ - deriv (j L f u) ρ * deriv (a L u) ρ < 0 := by
  have hf := (G.interior (L-ρ) ⟨sub_pos.mpr hρ.2,sub_lt_self L hρ.1⟩).2.1
  have ht := marking_range G.room hρ
  have hs := sin_pos_of_pos_of_lt_pi ht.1 ht.2
  have hn := mul_neg_of_neg_of_pos (neg_neg_of_pos hs) (sq_pos_of_pos (marking_deriv_pos G.room ρ))
  have hc := strict hu hf hn
  rw [mul_zero,mul_zero,zero_add] at hc
  rw [numerator L G.smoothF]
  exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (a_pos G.room hu ρ) hc)
    (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (sub_nonneg.mpr hu.2) hu.1) (sign hL h ρ))

#print axioms positive
#print axioms slope
#print axioms numerator
#print axioms concave
end Diameter.DirectReturn
