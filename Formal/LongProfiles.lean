import Formal.GlobalProfiles

/-!
# Choosing the same profiles with a long interval and a shorter splice

The extra derivative bound is used in the direct interpolation of the
meridian and angular scales in the original sphere marking.
-/
noncomputable section
open Real Filter Topology
open scoped ContDiff RealInnerProductSpace
namespace Diameter.Splice
open North SouthProfile Return FourFrame
variable {L : ℝ}
private theorem decreasing_sine_direct {x y : ℝ} (hx : L - x ≤ π / 2)
    (hy : y ≤ L) (hxy : x < y) : F L y < F L x := by
  apply Real.strictMonoOn_sin
  · exact ⟨by linarith [Real.pi_pos],by linarith⟩
  · exact ⟨by linarith [Real.pi_pos],hx⟩
  · linarith

theorem choose_short {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < m/2) :
    ∃ h τ : ℝ, let ℓ := length δ m
               let f := angle δ ℓ τ h
               0 < τ ∧ τ < h ∧ h < π/12 ∧ h < R/2 ∧ δ/2 < ℓ-h ∧ ContDiff ℝ ∞ f ∧
               (∀ s, s ≤ ℓ-h → f s = profile δ s) ∧
               (∀ s ∈ Set.Icc (ℓ+h) (ℓ+R), f s = F (ℓ+R) s) ∧
               (∀ s ∈ Set.Ioo 0 (ℓ+R), 0 < f s ∧ -1 < deriv f s ∧
                 deriv f s ≤ North.slope δ (f s) ∧ deriv (deriv f) s < 0) ∧
               (∀ᶠ s in 𝓝 (ℓ+R), f s = F (ℓ+R) s) := by
  let ℓ := length δ m
  let h := min (m/4) (π/24)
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
      (decreasing_sine_direct hs₁ (by linarith [R_pos]) hlt))
  have hright : 0 < profile δ (ℓ+h) - F (ℓ+R) (ℓ+h) := by
    apply sub_pos.mpr
    have hlt : ℓ < ℓ+h := by linarith
    exact (decreasing_sine_direct hs₂ (by linarith [R_pos]) hlt).trans
      (he.symm.trans_lt (profile_mono δ hlt))
  have hu : 0 < profile δ (ℓ-h) := profile_pos δ (by linarith)
  have hv : 0 < F (ℓ+R) (ℓ+h) := F_pos ⟨by linarith [R_pos],by linarith⟩
  obtain ⟨τ,hτ,hmin⟩ := exists_between
    (lt_min hh (lt_min hleft (lt_min hright (lt_min hu hv))))
  simp only [lt_min_iff] at hmin
  obtain ⟨hτ',hg₁,hg₂,hu',hv'⟩ := hmin
  refine ⟨h,τ,hτ,hτ',(min_le_right _ _).trans_lt (by linarith [Real.pi_pos]),hh',hb,angle_smooth hτ hg₁,fun _ hs => angle_north hs,
    fun _ hs => (angle_south_local hτ hh hg₂ hs).eq_of_nhds,?_,?_⟩
  · exact fun _ hs => angle_estimate hδ hτ hh hh' hg₁ hg₂ hu' hv' hs
  · exact angle_south_local hτ hh hg₂ ⟨by linarith [R_pos],le_rfl⟩


lemma long_interval {δ : ℝ} (hδ : 0 < δ) (h : δ^2 ≤ m^3/(16*π)) :
    π ≤ length δ m := by
  have hp := m_pos
  have hm : m/2 < m := by linarith
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope (length δ) (density δ) hm
    (length_smooth δ).continuous.continuousOn (fun x _ => length_derivative δ x)
  have h1 := Real.add_one_le_exp (x^2/(2*δ^2))
  change _ ≤ density δ x at h1
  rw [he] at h1
  have h2 := (le_div_iff₀ (by positivity : 0 < 16 * π)).mp h
  have h3 : m^2 / (8*δ^2) ≤ (length δ m - length δ (m/2))/(m-m/2) := by
    apply le_trans _ h1
    field_simp
    nlinarith [hx.1]
  have h4 := (div_le_div_iff₀ (by positivity : 0 < 8*δ^2) (by linarith : 0 < m-m/2)).mp h3
  apply le_of_mul_le_mul_right _ (show 0 < 16*δ^2 by positivity)
  have h5 := mul_nonneg (sq_nonneg δ) (length_pos δ (half_pos hp)).le
  linarith only [h2,h4,h5]

def Returns (L : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ ρ ∈ Set.Icc (5*π/12) (π/2), 0 ≤ deriv f (L-ρ)

theorem construct_long {A c : ℝ} (hA : 0 < A) (hc : 0 < c) :
    ∃ ε L : ℝ, ∃ f w : ℝ → ℝ, 0 < ε ∧ ε < c ∧ ε < 1/4 ∧ ε*A < 1/4 ∧
      π ≤ L ∧ Returns L f ∧ Good L ε A f w := by
  obtain ⟨C, hC, hb⟩ := cutoff_bound
  obtain ⟨δ₀,h₀,h₁,h₂⟩ := choose_delta hA m_pos hC
  have hp := m_pos
  let δ := min δ₀ (√(m^3/(16*π)))
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : δ < m / 2 := (min_le_left _ _).trans_lt h₁
  have hsmall := (pow_le_pow_left₀ hδ.le (show δ ≤ δ₀ from min_le_left _ _) 3).trans h₂
  have hlong := long_interval hδ ((Real.le_sqrt hδ.le (by positivity)).mp (min_le_right _ _))
  obtain ⟨hang, hrad⟩ := margins hA m_pos hC hδ hsmall
  obtain ⟨h, τ, hτ, hτh, hπ, hR, hδc, hsm, hn, hs, hint, hpole⟩ := choose_short hδ hδ'
  let ℓ := length δ m
  let L := ℓ + R
  have hL : π/2 < L := by
    unfold L
    rw [add_comm]
    exact Marking.room δ
  have hτR : τ < R := by linarith [R_pos]
  have hδℓ : δ/2 < ℓ-τ := by change δ/2 < ℓ-h at hδc; linarith
  have ht : 0 < min c (min (1/4) (1/(4*A))) := by positivity
  obtain ⟨ε, he, hcap, h1, hA1, hlen⟩ := choose_epsilon ht hA m_pos
    (show 0 < L by linarith [Real.pi_pos])
  obtain ⟨hεc, hrest⟩ := lt_min_iff.mp hcap
  obtain ⟨he1, he2⟩ := lt_min_iff.mp hrest
  have heA : ε*A < 1/4 := by
    rw [lt_div_iff₀ (by positivity : 0 < 4*A)] at he2
    linarith
  let f := angle δ ℓ τ h
  let w := fiber δ ℓ τ ε A
  have eg : ∀ s : ℝ, s ≤ δ/2 → f =ᶠ[𝓝 s] profile δ := by
    intro s hx
    filter_upwards [gt_mem_nhds (hx.trans_lt hδc)] with x hx'
    exact hn x hx'.le
  have estimates := fun (s : ℝ) (hx : s ∈ Set.Icc 0 L) =>
    fiber_estimates (ℓ := ℓ) δ hτ hτR.le he hA he1 heA hlen hx.1 hx.2
  have hret : Returns L f := by
    intro ρ hρ
    have ht : L-ρ < ℓ-h := by unfold L R; linarith [hρ.1]
    have heq : f =ᶠ[𝓝 (L-ρ)] profile δ := (gt_mem_nhds ht).mono (fun _ hv => hn _ hv.le)
    rw [heq.deriv_eq,deriv_profile]
    exact (Real.exp_pos _).le
  refine ⟨ε, L, f, w, he, hεc, he1, heA, le_trans hlong (le_add_of_nonneg_right R_pos.le), hret, hL, hsm, fiber_regular _ _ _ _ hτ, ?_,
    pole_germ (eg 0 (by positivity)) (pole_profile hδ), pole_south hpole,
    fiber_even_north hτ hδ _ _ _, fiber_even_south hτ hτR hδ hδℓ _ _,
    fun s hx => (estimates s hx).1, ?_, ?_⟩
  · refine ⟨h, hτ.trans hτh, hR, ?_⟩
    intro s hx
    have hleft : ℓ+h ≤ s := by simpa [L] using hx.1
    exact ⟨hs s ⟨hleft, hx.2⟩, fiber_south hτ hδ hδℓ ε A (by linarith) hx.2⟩
  · intro s hx
    obtain ⟨hf, hlo, hhi, hsecond⟩ := hint s hx
    exact ⟨hf, hsecond, abs_lt.mpr ⟨hlo, hhi.trans_lt (slope_lt_one hδ hf)⟩⟩
  · intro s hx
    obtain ⟨hf, hlo, hhi, hsecond⟩ := hint s hx
    obtain ⟨hr, hw, hwd, hw1, hdr⟩ := estimates s ⟨hx.1.le, hx.2.le⟩
    refine ⟨hf, hr, ?_, angular_interval hf hr hw
      (angular_loss hδ hf hr hw hwd hdr hang) hlo hhi, hw1⟩
    rcases le_or_gt s (δ/2) with hearly | hlate
    · have hz := eg s hearly
      have hfs : f s ≤ δ/2 := hz.self_of_nhds.trans_le ((profile_le δ hx.1.le).trans hearly)
      have hη := hb (s/δ) ⟨div_nonneg hx.1.le hδ.le,
        (div_le_iff₀ hδ).mpr (by linarith)⟩
      have hq : deriv (deriv w) s ≤ speed ε A m / δ * C := by
        rw [show w = fiber δ ℓ τ ε A from rfl, fiber_early ε A hτ hδℓ hearly]
        exact mul_le_mul_of_nonneg_left hη (div_nonneg (hw.trans hwd) hδ.le)
      have hgt := (speed_bounds he h1 hA hA1 m_pos m_le hlen).1
      have heq : -deriv (deriv f) s / f s = radial δ (f s) := by
        rw [hz.deriv.deriv_eq, hz.self_of_nhds, radial_identity δ hx.1.ne']
      rw [heq]
      exact radial_loss hδ hf hr hC hgt hdr (Or.inr ⟨hfs, hq⟩) hrad
    · have hneg := fiber_late hτ hτR.le hδ he hA heA hlate (ℓ := ℓ) hx.2.le
      rw [max_eq_right hneg, mul_zero, zero_div]
      exact div_pos (neg_pos.mpr hsecond) hf


#print axioms construct_long
end Diameter.Splice
