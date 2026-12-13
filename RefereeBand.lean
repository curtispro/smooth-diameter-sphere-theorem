import Formal.BandLimit

/- A uniform scale threshold for all 1 < k < 2, including the first
   few terms of any prescribed sequence. Follows the comparison in
   BandLimit.eventually_fits, with k controlled by an interval. -/
noncomputable section
open Real Filter Topology Set
namespace Diameter.BandLimit
open Blend Sine
set_option maxHeartbeats 1200000

theorem referee_band {c T : ℝ} (hc : 0 < c) (hc' : c < 1) (hT : 0 < T) :
    ∃ d : ℝ, 0 < d ∧ ∀ k a : ℝ, 1 < k → k < 2 → 0 < a → a < d →
        Fits c k a T (π/16) 1 := by
  have hγ : 0 < π/16 := by positivity
  have hs := sin_pos_of_pos_of_lt_pi hγ (by linarith [pi_pos])
  have htol : c < (1 + 1) * c := by linarith
  obtain ⟨M, hM⟩ := eventually_atTop.mp ((scale_limit c).eventually_lt_const htol)
  have mx : 0 < max T M := lt_of_lt_of_le hT (le_max_left _ _)
  refine ⟨sin (π/16) / (2 * max T M), div_pos hs (by positivity), ?_⟩
  intro k a hk hk2 ha hd
  have hk₁ := zero_lt_one.trans hk
  have hi : k ≤ 1 + 1 := by linarith
  refine ⟨hi, ?_⟩
  intro θ hθ
  have hb : θ ∈ Ioo 0 π := ⟨hγ.trans_le hθ.1, by linarith [hθ.2]⟩
  have hq : max T M < q k a (θ / k) := by
    unfold q
    rw [mul_div_cancel₀ _ hk₁.ne']
    apply (lt_div_iff₀ (mul_pos hk₁ ha)).mpr
    calc
      _ ≤ max T M * (2 * a) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hk2.le ha.le) mx.le
      _ = a * (2 * max T M) := by ring
      _ < sin (π/16) := (lt_div_iff₀ (by positivity : 0 < 2 * max T M)).mp hd
      _ ≤ sin θ := band_sin hγ hθ
  have hl : 0 < link c θ := mul_pos hc (sin_pos_of_pos_of_lt_pi hb.1 hb.2)
  have hlo := radius_lower hc' hk₁ ha hb
  have hw := (div_pos hl hk₁).trans_le hlo
  refine ⟨⟨hb,(le_max_left T M).trans_lt hq⟩, hl, hw, ?_, ?_⟩
  · exact ((div_le_iff₀ hk₁).mp hlo).trans
      (by rw [mul_comm (1 + 1)]; exact mul_le_mul_of_nonneg_left hi hw.le)
  · have hsc := (hM _ ((le_max_right T M).trans hq.le)).le
    have hsin := sin_pos_of_pos_of_lt_pi hb.1 hb.2
    rw [radius, OneProfile.scaled_radius c hk₁ ha (div_pos hb.1 hk₁)
      ((div_lt_div_iff_of_pos_right hk₁).mpr hb.2), mul_div_cancel₀ _ hk₁.ne']
    calc
      _ ≤ sin θ / k * ((1 + 1) * c) :=
        mul_le_mul_of_nonneg_left hsc (div_pos hsin hk₁).le
      _ ≤ sin θ * ((1 + 1) * c) :=
        mul_le_mul_of_nonneg_right (div_le_self hsin.le hk.le) (by positivity)
      _ = (1 + 1) * link c θ := by unfold link; ring

#print axioms referee_band
end Diameter.BandLimit
