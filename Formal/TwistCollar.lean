import Formal.StereoBase

/-! The closed support cap lies in the interior of the region where
the original round metric and exponential radius are unchanged. -/
noncomputable section
open Real Filter Topology Set
open scoped RealInnerProductSpace ContDiff
namespace Diameter.Stereo
open TwistMetric TwistNorth TwistMark Marking
variable {L ε A : ℝ} {f w : ℝ → ℝ}
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

theorem cap_collar (G : Splice.Good L ε A f w) (he : 0 < ε)
    {x : Space} (hc : Compression.height (embed x) ≤ a) :
    ∀ᶠ y in 𝓝 x, ‖y‖ = 1 → (base G he).W y = ContinuousLinearMap.id ℝ Space ∧
      (base G he).r y = √ε * exp (ε*A*(-⟪y,N⟫)/2) := by
  obtain ⟨h,h₀,hh,H⟩ := G.south
  unfold SouthProfile.R at *
  let δ := π/4-h/2
  have hδ : π/6 < δ := by unfold δ; linarith
  have hδ' : δ ≤ π/4 := by unfold δ; linarith
  have hl : lat x < 1 - cos δ := by
    have ht := cos_lt_cos_of_nonneg_of_le_pi (by linarith [pi_pos] : 0 ≤ π/6)
      (by linarith [pi_pos] : δ ≤ π) hδ
    rw [TwistNorth.latitude] at hc
    unfold a Compression.capHeight at hc
    unfold lat
    linarith
  filter_upwards [lat_smooth.continuous.continuousAt.eventually (gt_mem_nhds hl)] with y hy
  intro hn
  change W G.room f y = _ ∧ rad G.room ε A w y = _
  rw [W,rad,dir_eq hn]
  by_cases hp : 0 < lat y
  · have hy' := lat_eq hn hp
    have hc' : theta (t y) ≤ δ := by
      by_contra! he
      have hd := cos_lt_cos_of_nonneg_of_le_pi (by linarith [pi_pos] : 0 ≤ δ)
        (theta_le (norm_nonneg _)) he
      change cos (theta (t y)) < cos δ at hd
      linarith
    have hx := rho_of_small G.room (show theta (t y) ≤ 5*π/12 by linarith [pi_pos])
    have hr : L - s G.room (t y) = theta (t y) := by rw [s,hx]; ring
    have hd : s G.room (t y) ∈ Icc (L-π/3+h) L := by
      unfold δ at *
      constructor <;> linarith [theta_pos (t y)]
    have hs := sin_pos_of_pos_of_lt_pi (theta_pos (t y)) (by linarith [pi_pos])
    have hb := breadth_spec G (t y)
    rw [(H _ hd).1,SouthProfile.F,hr] at hb
    have hb' := mul_right_cancel₀ hs.ne' (hb.trans (one_mul _).symm)
    have ha := adjust_spec G (t y)
    rw [hb',slope,hx,(marking_derivative _ _).deriv,ψ_one (by linarith [pi_pos])] at ha
    simp only [sub_self,mul_zero,add_zero,inv_one,add_eq_left] at ha
    have ha' := (mul_eq_zero.mp ha).resolve_right (pow_ne_zero _ hs.ne')
    rw [rawW,rawR,if_pos hp,if_pos hp]
    constructor
    · apply ContinuousLinearMap.ext; intro X
      change breadth G.room f (t y) • X + adjust G.room f (t y) • (⟪v y,X⟫ • v y) = X
      rw [hb',ha',one_smul,zero_smul,add_zero]
    · have hcos : cos (theta (t y)) = -⟪y,N⟫ := by unfold lat at hy'; linarith
      rw [num,(H _ hd).2,SouthProfile.r,SouthProfile.radius,SouthProfile.height,hr,hcos]
  · rw [rawW,rawR,if_neg hp,if_neg hp,lat,show 1-(1+⟪y,N⟫) = -⟪y,N⟫ by ring]
    exact ⟨rfl,rfl⟩

#print axioms cap_collar
end Diameter.Stereo
