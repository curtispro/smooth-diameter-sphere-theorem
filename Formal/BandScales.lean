import Formal.OneProfile
import Formal.Varying

/-!
# Choosing the scale on the actual varying band

All estimates use the meridian coordinate. There is no appeal to openness
of curvature, no inverse coordinate at the equator and no limiting tensor
among the inputs. The letter a denotes the positive length scale.
-/
noncomputable section
open Filter Topology Real CapProfile
namespace Diameter.Band

structure Settings (κ K t₀ α c : ℝ) : Prop where
  lower : 0 < κ
  bound : 0 ≤ K
  start : 1 ≤ t₀
  start' : 64 / κ ≤ t₀
  slow : 0 < α
  small : α*K + α^2*(K+K^2) ≤ 1/16
  mixed : (2*K*α)^2 < κ/64
  blend : 0 < c
  blend' : c < 1/2
  close : c * finish α t₀ ≤ f t₀ / 2

variable {κ K t₀ α c k a s t : ℝ}

theorem choose (hk : 0 < κ) (hK : 0 ≤ K) :
    ∃ t₀ α c : ℝ, Settings κ K t₀ α c := by
  let b := max 1 (64/κ)
  have hb : 0 < b := lt_max_of_lt_left zero_lt_one
  have hf : Continuous (fun r : ℝ => r*K + r^2*(K+K^2)) := by fun_prop
  have hg : Continuous (fun r : ℝ => (2*K*r)^2) := by fun_prop
  have h₁ := (hf.continuousAt (x := 0)).continuousWithinAt (s := Set.Ioi 0)
  have h₂ := (hg.continuousAt (x := 0)).continuousWithinAt (s := Set.Ioi 0)
  have h₃ : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  obtain ⟨r, hr, hr₁, hr₂⟩ := (h₃.and
    ((h₁.tendsto.eventually (gt_mem_nhds (b := (1/16:ℝ)) (by norm_num))).and
    (h₂.tendsto.eventually (gt_mem_nhds (b := κ/64) (by simp; positivity))))).exists
  have hT := hb.trans (finish_gt_start hr hb)
  obtain ⟨c, hc, hc'⟩ := exists_between (lt_min (by norm_num : (0:ℝ) < 1/2)
    (div_pos (half_pos (f_pos hb)) hT))
  obtain ⟨hl, hu⟩ := lt_min_iff.mp hc'
  exact ⟨b,r,c,hk,hK,le_max_left _ _,le_max_right _ _,hr,hr₁.le,hr₂,hc,hl,
    ((lt_div_iff₀ hT).mp hu).le⟩

def speed (k a s : ℝ) := cos (k*s)/(a*Sine.q k a s)
def ratio (c t : ℝ) := t*deriv (Blend.F c) t / Blend.F c t
def bend (c t : ℝ) := -(t^2)*deriv (deriv (Blend.F c)) t / Blend.F c t

theorem Settings.tpos (g : Settings κ K t₀ α c) : 0 < t₀ := zero_lt_one.trans_le g.start

theorem Settings.Tpos (g : Settings κ K t₀ α c) : 0 < finish α t₀ :=
  g.tpos.trans (finish_gt_start g.slow g.tpos)

theorem Settings.c_lt (g : Settings κ K t₀ α c) : c < 1 := by linarith [g.blend']

theorem Settings.profile (g : Settings κ K t₀ α c)
    (ht : t ∈ Set.Icc t₀ (finish α t₀)) :
    0 < Blend.F c t ∧ Blend.F c t ≤ 2*f t ∧
    1/2 ≤ ratio c t ∧ ratio c t ≤ 1 ∧ 1/8 ≤ bend c t := by
  have ht₁ := g.start.trans ht.1
  have hp := g.tpos.trans_le ht.1
  have hf := f_pos hp
  have hm : StrictMono f :=
    strictMono_of_deriv_pos (fun x => by rw [CapProfile.deriv_f]; exact CapProfile.slope_pos _)
  have hx : c*t ≤ (1-c)*f t := by
    calc
      _ ≤ c*finish α t₀ := mul_le_mul_of_nonneg_left ht.2 g.blend.le
      _ ≤ f t₀ / 2 := g.close
      _ ≤ f t / 2 := by linarith [hm.monotone ht.1]
      _ ≤ _ := by nlinarith [g.blend']
  have hc := g.c_lt
  have hF := Blend.F_pos g.blend.le hc hp
  have hb : Blend.F c t ≤ 2*((1-c)*f t) := by unfold Blend.F; linarith
  have hf' : Blend.F c t ≤ 2*f t := by nlinarith [g.blend]
  refine ⟨hF,hf',Blend.elasticity_lower g.blend.le hc hp,
    Blend.elasticity_le_one g.blend.le hc hp,?_⟩
  have hr := (div_le_iff₀ (by positivity : 0 < 4*t^2)).mp (radial_lower ht₁)
  have he := mul_le_mul_of_nonneg_right hr (mul_pos (sub_pos.mpr hc) hf).le
  rw [bend, Blend.second_F, le_div_iff₀ hF]
  linarith only [he,hb]

/-- Estimates on the entire inverse image of the band, in either branch.
The quotient v²w² is bounded without any upper bound on the clock length. -/
structure Bounds (κ k v w p H : ℝ) : Prop where
  wpos : 0 < w
  pmin : 1/2 ≤ p
  pmax : p ≤ 1
  radial : 1/8 ≤ H
  rapid : 32*k^2 ≤ v^2
  thin : v^2*w^2 ≤ κ/16
  vpos : 0 < v^2

theorem Settings.bounds (g : Settings κ K t₀ α c)
    (hk : 0 < k) (ha : 0 < a) (hscale : k*a*finish α t₀ < 1/8)
    (ht : Sine.q k a s ∈ Set.Icc t₀ (finish α t₀)) :
    Bounds κ k (speed k a s) (Sine.w (Blend.F c) k a s)
      (ratio c (Sine.q k a s)) (bend c (Sine.q k a s)) := by
  let t := Sine.q k a s
  have hp : 0 < t := g.tpos.trans_le ht.1
  obtain ⟨hF,hF',hp₁,hp₂,hH⟩ := g.profile ht
  have hq : k*a*t < 1/8 := (mul_le_mul_of_nonneg_left ht.2 (mul_pos hk ha).le).trans_lt hscale
  have htr : cos (k*s)^2 + (k*a*t)^2 = 1 := Sine.trig hk ha s
  have hv : 32*k^2 ≤ speed k a s ^ 2 := by
    change 32*k^2 ≤ (cos (k*s)/(a*t))^2
    rw [div_pow, le_div_iff₀ (by positivity : 0 < (a*t)^2)]
    have h₀ := pow_le_pow_left₀ (by positivity : 0 ≤ k*a*t) hq.le 2
    nlinarith only [htr,h₀]
  refine ⟨mul_pos ha hF,hp₁,hp₂,hH,hv,?_,lt_of_lt_of_le (by positivity) hv⟩
  have hT : 64/κ ≤ t := g.start'.trans ht.1
  have hκ := g.lower
  have hz : 4/t ≤ κ/16 := by
    rw [div_le_iff₀ hp]
    linarith only [(div_le_iff₀ hκ).mp hT]
  have hcos : cos (k*s)^2 ≤ 1 := by linarith [sq_nonneg (k*a*t)]
  change (cos (k*s)/(a*t))^2 * (a*Blend.F c t)^2 ≤ κ/16
  calc
    _ = cos (k*s)^2 * (Blend.F c t)^2/t^2 := by field_simp
    _ ≤ 1 * (2*f t)^2/t^2 := by
      exact div_le_div_of_nonneg_right (mul_le_mul hcos
        (pow_le_pow_left₀ hF.le hF' 2) (sq_nonneg _) zero_le_one) (sq_nonneg _)
    _ = 4 * (f t ^ 2 / t ^ 2) := by ring
    _ ≤ 4*(1/t) := mul_le_mul_of_nonneg_left (f_sq_div_sq_bound hp) (by norm_num)
    _ = 4/t := by ring
    _ ≤ _ := hz

theorem Settings.scales (g : Settings κ K t₀ α c) (hk : 1 < k) {b : ℝ} (hb : 0 < b) :
    ∃ a : ℝ, 0 < a ∧ a < b ∧ k*a*finish α t₀ < 1/8 ∧
      ∀ s : ℝ, 0 < s → s < π/k → Sine.test (Blend.F c) k a s := by
  obtain ⟨d,hd,hd'⟩ := OneProfile.small g.blend g.c_lt hk
  have hk' : 0 < k := zero_lt_one.trans hk
  have hT := g.Tpos
  obtain ⟨a,ha,ha'⟩ := exists_between (lt_min hb (lt_min hd
    (div_pos (show (0:ℝ) < 1/8 by norm_num) (mul_pos hk' hT))))
  obtain ⟨hab,hh⟩ := lt_min_iff.mp ha'
  obtain ⟨had,ht⟩ := lt_min_iff.mp hh
  refine ⟨a, ha, hab, ?_, hd' a ha had⟩
  linarith only [(lt_div_iff₀ (mul_pos hk' hT)).mp ht]

#print axioms choose
#print axioms Settings.profile
#print axioms Settings.bounds
#print axioms Settings.scales
end Diameter.Band
