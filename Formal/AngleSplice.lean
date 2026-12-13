import Formal.RoundMax
import Formal.SouthProfile

/-!
# A smooth concave splice of the northern and southern angular radii

The smoothed minimum is used only on the branch where the southern
sine is decreasing. At the northern cutoff it agrees with the original
profile throughout a neighborhood. No derivative of a partition of unity
enters the strict concavity estimate.
-/
noncomputable section
open Filter Topology
open scoped ContDiff Real
namespace Diameter.Splice
open North SouthProfile RoundMax

variable {δ ℓ τ h s L : ℝ}

/-- The northern pole is protected by stopping the smoothed minimum
before the sine could pass through earlier oscillations. -/
def angle (δ ℓ τ h s : ℝ) : ℝ :=
  if s ≤ ℓ-h then profile δ s else profile δ s - H τ (profile δ s - F (ℓ+R) s)

private def blend (U V : ℝ → ℝ) (τ s : ℝ) : ℝ := U s - H τ (U s - V s)

private theorem blend_smooth {U V : ℝ → ℝ} (hU : ContDiff ℝ ∞ U) (hV : ContDiff ℝ ∞ V)
    (hτ : 0 < τ) : ContDiff ℝ ∞ (blend U V τ) :=
  hU.sub ((RoundMax.smooth hτ).comp (hU.sub hV))

private theorem blend_first {U V : ℝ → ℝ} (hU : ContDiff ℝ ∞ U) (hV : ContDiff ℝ ∞ V)
    (hτ : 0 < τ) (s : ℝ) :
    deriv (blend U V τ) s =
      deriv U s - deriv (H τ) (U s - V s) * (deriv U s - deriv V s) := by
  have du := (hU.differentiable (by simp) s).hasDerivAt
  have dv := (hV.differentiable (by simp) s).hasDerivAt
  have dh := ((RoundMax.smooth hτ).differentiable (by simp) (U s - V s)).hasDerivAt
  exact (du.fun_sub (dh.comp s (du.fun_sub dv))).deriv

private theorem blend_second {U V : ℝ → ℝ} (hU : ContDiff ℝ ∞ U) (hV : ContDiff ℝ ∞ V)
    (hτ : 0 < τ) (s : ℝ) :
    deriv (deriv (blend U V τ)) s =
      (1 - deriv (H τ) (U s - V s)) * deriv (deriv U) s +
      deriv (H τ) (U s - V s) * deriv (deriv V) s -
      deriv (deriv (H τ)) (U s - V s) * (deriv U s - deriv V s)^2 := by
  have du := (hU.differentiable (by simp) s).hasDerivAt
  have dv := (hV.differentiable (by simp) s).hasDerivAt
  have ddu := ((contDiff_infty_iff_deriv.mp hU).2.differentiable (by simp) s).hasDerivAt
  have ddv := ((contDiff_infty_iff_deriv.mp hV).2.differentiable (by simp) s).hasDerivAt
  have ddh := ((contDiff_infty_iff_deriv.mp (RoundMax.smooth hτ)).2.differentiable
    (by simp) (U s - V s)).hasDerivAt
  rw [show deriv (blend U V τ) = fun t => deriv U t -
    deriv (H τ) (U t - V t) * (deriv U t - deriv V t)
    from funext (blend_first hU hV hτ)]
  refine ((ddu.fun_sub ((ddh.comp s (du.fun_sub dv)).fun_mul (ddu.fun_sub ddv))).congr_deriv ?_).deriv
  simp only [Function.comp_apply]
  ring

private theorem blend_jets {U V : ℝ → ℝ} (hU : ContDiff ℝ ∞ U) (hV : ContDiff ℝ ∞ V)
    (hτ : 0 < τ) (h₁ : deriv V s ≤ deriv U s)
    (h₂ : deriv (deriv U) s < 0) (h₃ : deriv (deriv V) s < 0) :
    deriv V s ≤ deriv (blend U V τ) s ∧ deriv (blend U V τ) s ≤ deriv U s ∧
    deriv (deriv (blend U V τ)) s < 0 := by
  obtain ⟨hlo,hhi,hcurv⟩ := slopes hτ (U s - V s)
  rw [blend_first hU hV hτ, blend_second hU hV hτ]
  refine ⟨?_,sub_le_self _ (mul_nonneg hlo (sub_nonneg.mpr h₁)),?_⟩
  · linarith only [mul_le_of_le_one_left (sub_nonneg.mpr h₁) hhi]
  · have hc := mul_nonneg hcurv (sq_nonneg (deriv U s - deriv V s))
    have hp := sub_nonneg.mpr hhi
    rcases lt_or_eq_of_le hlo with hpos | heq
    · linarith only [mul_nonpos_of_nonneg_of_nonpos hp h₂.le,
        mul_neg_of_pos_of_neg hpos h₃,hc]
    · rw [← heq, sub_zero, one_mul, zero_mul, add_zero]
      exact lt_of_le_of_lt (sub_le_self _ hc) h₂

private theorem decreasing_sine {x y : ℝ} (hx : L - x ≤ π / 2)
    (hy : y ≤ L) (hxy : x < y) : F L y < F L x := by
  apply Real.strictMonoOn_sin
  · exact ⟨by linarith [Real.pi_pos],by linarith⟩
  · exact ⟨by linarith [Real.pi_pos],hx⟩
  · linarith

private theorem sine_jets (hs : L - s ∈ Set.Ioo 0 (π/2)) :
    0 < F L s ∧ -1 < deriv (F L) s ∧ deriv (F L) s < 0 ∧ deriv (deriv (F L)) s < 0 := by
  have hp : 0 < F L s := Real.sin_pos_of_pos_of_lt_pi hs.1 (by linarith [hs.2,Real.pi_pos])
  have hc : 0 < height L s :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hs.1,Real.pi_pos],hs.2⟩
  have he : F L s ^ 2 + height L s ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  rw [deriv_F,second_F]
  exact ⟨hp,by nlinarith [sq_pos_of_pos hp],neg_neg_of_pos hc,neg_neg_of_pos hp⟩

private theorem profile_concave (hδ : 0 < δ) (hs : 0 < s) :
    deriv (deriv (profile δ)) s < 0 := by
  rw [(profile_second δ s).deriv]
  apply mul_neg_of_neg_of_pos (neg_neg_of_pos (profile_pos δ hs))
  unfold North.radial
  positivity

private theorem slope_compare {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    slope δ y ≤ slope δ x := by
  unfold North.slope
  rw [Real.exp_le_exp, neg_le_neg_iff]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hx hxy 2) (by positivity)

theorem angle_north (hs : s ≤ ℓ-h) : angle δ ℓ τ h s = profile δ s :=
  if_pos hs

private theorem north_local (hτ : 0 < τ)
    (hgap : τ < F (ℓ+R) (ℓ-h) - profile δ (ℓ-h)) (hs : s ≤ ℓ-h) :
    angle δ ℓ τ h =ᶠ[𝓝 s] profile δ := by
  rcases hs.lt_or_eq with hs' | rfl
  · exact (gt_mem_nhds hs').mono fun _ h' => angle_north (le_of_lt h')
  · have hct : Continuous (fun t => profile δ t - F (ℓ+R) t) :=
      (profile_smooth δ).continuous.sub (smooth_F _).continuous
    have he : ∀ᶠ t in 𝓝 (ℓ-h), profile δ t - F (ℓ+R) t < -τ :=
      hct.continuousAt.tendsto.eventually_lt_const (by linarith only [hgap])
    apply he.mono
    intro t ht
    unfold angle
    split
    · rfl
    · rw [low hτ ht.le,sub_zero]

private theorem south_local (hs : ℓ-h < s) :
    angle δ ℓ τ h =ᶠ[𝓝 s] blend (profile δ) (F (ℓ+R)) τ :=
  (lt_mem_nhds hs).mono fun _ h' => if_neg (not_le_of_gt h')

theorem angle_smooth (hτ : 0 < τ) (hgap : τ < F (ℓ+R) (ℓ-h) - profile δ (ℓ-h)) :
    ContDiff ℝ ∞ (angle δ ℓ τ h) := by
  refine contDiff_iff_contDiffAt.mpr fun t => ?_
  rcases le_or_gt t (ℓ-h) with ht | ht
  · exact (profile_smooth δ).contDiffAt.congr_of_eventuallyEq (north_local hτ hgap ht)
  · exact (blend_smooth (profile_smooth δ) (smooth_F _) hτ).contDiffAt.congr_of_eventuallyEq
      (south_local ht)

/-- From the end of the collar to the south pole the smoothed profile is
exactly the prescribed sine, even locally at the two ends of this interval. -/
theorem angle_south_local (hτ : 0 < τ) (hh : 0 < h)
    (hgap : τ < profile δ (ℓ+h) - F (ℓ+R) (ℓ+h))
    (hs : s ∈ Set.Icc (ℓ+h) (ℓ+R)) :
    angle δ ℓ τ h =ᶠ[𝓝 s] F (ℓ+R) := by
  have hv : F (ℓ+R) s ≤ F (ℓ+R) (ℓ+h) := by
    rcases hs.1.lt_or_eq with hst | hst
    · exact (decreasing_sine (by unfold R; linarith [Real.pi_pos]) hs.2 hst).le
    · rw [hst]
  have hu := (profile_mono δ).monotone hs.1
  have hct : Continuous (fun t => profile δ t - F (ℓ+R) t) :=
    (profile_smooth δ).continuous.sub (smooth_F _).continuous
  have he : ∀ᶠ t in 𝓝 s, τ < profile δ t - F (ℓ+R) t :=
    hct.continuousAt.tendsto.eventually_const_lt (by linarith only [hgap,hu,hv])
  have hs' : ℓ-h < s := by linarith [hs.1]
  refine (south_local hs').trans ?_
  apply he.mono
  intro t ht
  unfold blend
  rw [high hτ ht.le,sub_sub_cancel]

private theorem angle_positive (hτ : 0 < τ) (hh : 0 < h) (hh' : h < R/2)
    (hgap : τ < profile δ (ℓ+h) - F (ℓ+R) (ℓ+h))
    (hu : τ < profile δ (ℓ-h)) (hv : τ < F (ℓ+R) (ℓ+h))
    (hs : ℓ-h < s) (hs' : s < ℓ+R) : 0 < angle δ ℓ τ h s := by
  rcases le_or_gt (ℓ+h) s with hin | hin
  · rw [(angle_south_local hτ hh hgap ⟨hin,hs'.le⟩).eq_of_nhds]
    exact F_pos ⟨by linarith,by linarith⟩
  · have hu' := hu.trans (profile_mono δ hs)
    have hρ : ℓ+R-s ≤ π/2 := by unfold R at *; linarith
    have hv' := hv.trans (decreasing_sine hρ (by linarith [R_pos]) hin)
    have hb := (RoundMax.bounds hτ (profile δ s - F (ℓ+R) s)).2
    rw [(south_local hs).eq_of_nhds]
    unfold blend
    apply sub_pos.mpr
    apply hb.trans_lt
    rw [← lt_sub_iff_add_lt, max_lt_iff]
    constructor <;> linarith only [hu',hv']

theorem angle_estimate (hδ : 0 < δ) (hτ : 0 < τ) (hh : 0 < h) (hh' : h < R/2)
    (hgap₁ : τ < F (ℓ+R) (ℓ-h) - profile δ (ℓ-h))
    (hgap₂ : τ < profile δ (ℓ+h) - F (ℓ+R) (ℓ+h))
    (hu : τ < profile δ (ℓ-h)) (hv : τ < F (ℓ+R) (ℓ+h))
    (hs : s ∈ Set.Ioo 0 (ℓ+R)) :
    let f := angle δ ℓ τ h
    0 < f s ∧ -1 < deriv f s ∧ deriv f s ≤ North.slope δ (f s) ∧
    deriv (deriv f) s < 0 := by
  have hdu : 0 < deriv (profile δ) s := by rw [deriv_profile]; exact slope_pos _ _
  have hddu := profile_concave hδ hs.1
  dsimp only
  rcases le_or_gt s (ℓ-h) with hsn | hsn
  · have he := north_local hτ hgap₁ hsn
    rw [he.eq_of_nhds,he.deriv_eq,he.deriv.deriv_eq]
    exact ⟨profile_pos δ hs.1,by linarith only [hdu],(deriv_profile δ s).le,hddu⟩
  · have he := south_local (δ := δ) (τ := τ) hsn
    have hp := angle_positive hτ hh hh' hgap₂ hu hv hsn hs.2
    have hle : angle δ ℓ τ h s ≤ profile δ s := by
      rw [he.eq_of_nhds]
      exact sub_le_self _ (RoundMax.nonneg hτ _)
    have hρ : ℓ+R-s ∈ Set.Ioo 0 (π/2) := by
      refine ⟨by linarith [hs.2],?_⟩
      unfold R at hh' ⊢
      linarith only [hh',hsn]
    obtain ⟨_,hdv,hdv',hddv⟩ := sine_jets hρ
    obtain ⟨hl,hr,hc⟩ := blend_jets (profile_smooth δ) (smooth_F (ℓ+R)) hτ
      (hdv'.le.trans hdu.le) hddu hddv
    rw [he.deriv_eq,he.deriv.deriv_eq]
    exact ⟨hp,hdv.trans_le hl,hr.trans ((deriv_profile δ s).le.trans
      (slope_compare hp.le hle)),hc⟩

/-- Fix a collar first, then a positive rounding scale less than both
endpoint gaps and both positive radii. All these choices precede ε. -/
theorem choose_angle {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < m/2) :
    ∃ h τ : ℝ, let ℓ := length δ m
               let f := angle δ ℓ τ h
               0 < τ ∧ τ < h ∧ h < R/2 ∧ δ/2 < ℓ-h ∧ ContDiff ℝ ∞ f ∧
               (∀ s, s ≤ ℓ-h → f s = profile δ s) ∧
               (∀ s ∈ Set.Icc (ℓ+h) (ℓ+R), f s = F (ℓ+R) s) ∧
               (∀ s ∈ Set.Ioo 0 (ℓ+R), 0 < f s ∧ -1 < deriv f s ∧
                 deriv f s ≤ North.slope δ (f s) ∧ deriv (deriv f) s < 0) ∧
               (∀ᶠ s in 𝓝 (ℓ+R), f s = F (ℓ+R) s) := by
  let ℓ := length δ m
  let h := min (m/4) (π/12)
  have hh : 0 < h := lt_min (by linarith [m_pos]) (by linarith [Real.pi_pos])
  have hh' : h < R/2 := by
    unfold R
    exact (min_le_right _ _).trans_lt (by linarith [Real.pi_pos])
  have hb : δ/2 < ℓ-h := by
    have hl : m ≤ ℓ := le_length δ m_pos.le
    have hm : h ≤ m/4 := min_le_left _ _
    linarith only [hl,hm,hδ',m_pos]
  have hs₁ : ℓ+R-(ℓ-h) ≤ π/2 := by unfold R at hh' ⊢; linarith
  have hs₂ : ℓ+R-ℓ ≤ π/2 := by unfold R; linarith [Real.pi_pos]
  have he : profile δ ℓ = F (ℓ+R) ℓ := by simp [ℓ,F,m]
  have hleft : 0 < F (ℓ+R) (ℓ-h) - profile δ (ℓ-h) := by
    apply sub_pos.mpr
    have hlt : ℓ-h < ℓ := by linarith
    exact (profile_mono δ hlt).trans (he.trans_lt
      (decreasing_sine hs₁ (by linarith [R_pos]) hlt))
  have hright : 0 < profile δ (ℓ+h) - F (ℓ+R) (ℓ+h) := by
    apply sub_pos.mpr
    have hlt : ℓ < ℓ+h := by linarith
    exact (decreasing_sine hs₂ (by linarith [R_pos]) hlt).trans
      (he.symm.trans_lt (profile_mono δ hlt))
  have hu : 0 < profile δ (ℓ-h) := profile_pos δ (by linarith)
  have hv : 0 < F (ℓ+R) (ℓ+h) := F_pos ⟨by linarith [R_pos],by linarith⟩
  obtain ⟨τ,hτ,hmin⟩ := exists_between
    (lt_min hh (lt_min hleft (lt_min hright (lt_min hu hv))))
  simp only [lt_min_iff] at hmin
  obtain ⟨hτ',hg₁,hg₂,hu',hv'⟩ := hmin
  refine ⟨h,τ,hτ,hτ',hh',hb,angle_smooth hτ hg₁,fun _ hs => angle_north hs,
    fun _ hs => (angle_south_local hτ hh hg₂ hs).eq_of_nhds,?_,?_⟩
  · exact fun _ hs => angle_estimate hδ hτ hh hh' hg₁ hg₂ hu' hv' hs
  · exact angle_south_local hτ hh hg₂ ⟨by linarith [R_pos],le_rfl⟩

end Diameter.Splice
