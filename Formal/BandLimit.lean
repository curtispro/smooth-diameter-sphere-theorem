import Formal.OneProfile
import Mathlib.Topology.MetricSpace.GromovHausdorff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# A quantitative comparison with the spherical suspension

Identify the two pole pairs and match the coordinates (θ,y) away from them.
Only when the entire minimizing segment lies in the round region do we use
the two speed formulas for a common curve. If a minimizing segment enters
either cap, the route via that pole gives the desired estimate directly.

The metric hypotheses below concern compact metric spaces, their distances
to two poles, and the availability of minimizing curves with specified radial
and angular speeds. No equality of intrinsic and ambient band distances is used.
-/

noncomputable section
open Real Filter Topology Set GromovHausdorff
namespace Diameter.BandLimit

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- Scale is the meridian length per unit of angle, equal to 1/k for an
approximant and 1 for the limiting suspension. -/
structure Polar (X : Type*) [MetricSpace X] where
  angle : X → ℝ
  scale : ℝ
  N : X
  S : X
  pos : 0 < scale
  le_one : scale ≤ 1
  north : ∀ x, dist x N = scale * angle x
  south : ∀ x, dist x S = scale * (π - angle x)

def Between (x y z : X) : Prop := dist x z + dist z y = dist x y

theorem Polar.bound (P : Polar X) (x y : X) : dist x y ≤ π := by
  have hn := dist_triangle_right x y P.N
  have hs := dist_triangle_right x y P.S
  rw [P.north, P.north] at hn
  rw [P.south, P.south] at hs
  linarith [mul_le_mul_of_nonneg_right P.le_one pi_pos.le]

def band (γ : ℝ) := Icc γ (π - γ)

variable {γ ε : ℝ}

def Inside (P : Polar X) (x y : X) (γ : ℝ) : Prop :=
  ∀ z : X, Between x y z → P.angle z ∈ band γ

/-- A visit of a minimizing segment to a cap increases the cost of
routing through that pole by at most twice the cap radius. -/
theorem via_pole (x y z p : X) (hz : Between x y z) (h : dist z p ≤ γ) :
    dist x p + dist y p ≤ dist x y + 2 * γ := by
  unfold Between at hz
  have hy := dist_triangle y z p
  rw [dist_comm y z] at hy
  linarith [dist_triangle x z p]

theorem Polar.escape (P : Polar X) (hγ : 0 < γ) (x y : X) (h : ¬ Inside P x y γ) :
    dist x P.N + dist y P.N ≤ dist x y + 2 * γ ∨
    dist x P.S + dist y P.S ≤ dist x y + 2 * γ := by
  unfold Inside at h
  push_neg at h
  obtain ⟨z, hz, hout⟩ := h
  by_cases hn : P.angle z ≤ γ
  · left
    apply via_pole x y z P.N hz
    rw [P.north]
    exact (mul_le_mul_of_nonneg_left hn P.pos.le).trans
      (mul_le_of_le_one_left hγ.le P.le_one)
  · right
    have hs : π - P.angle z ≤ γ := by
      by_contra! hc
      exact hout ⟨le_of_not_ge hn, by linarith⟩
    apply via_pole x y z P.S hz
    rw [P.south]
    exact (mul_le_mul_of_nonneg_left hs P.pos.le).trans
      (mul_le_of_le_one_left hγ.le P.le_one)

/-- Local comparison is required only for pairs whose metric interval
stays in the band. -/
def InBandBound (P : Polar X) (f : X → Y) (γ ε : ℝ) : Prop :=
  ∀ x y, Inside P x y γ → dist (f x) (f y) ≤ (1 + ε) * dist x y

theorem compare (P : Polar X) (Q : Polar Y) (f : X → Y) (hγ : 0 < γ) (he : 0 < ε)
    (hf : ∀ x, Q.angle (f x) = P.angle x) (hs : Q.scale ≤ (1 + ε) * P.scale)
    (hb : InBandBound P f γ ε) (x y : X) :
    dist (f x) (f y) - dist x y ≤ ε * π + (1 + ε) * (2 * γ) := by
  have hp : 0 < 1 + ε := by positivity
  have h : dist (f x) (f y) ≤ (1 + ε) * (dist x y + 2 * γ) := by
    by_cases hi : Inside P x y γ
    · exact (hb x y hi).trans (mul_le_mul_of_nonneg_left (by linarith) hp.le)
    have hroute (p : X) (q : Y) (ha : dist x p + dist y p ≤ dist x y + 2 * γ)
        (hcompat : ∀ w, dist (f w) q ≤ (1 + ε) * dist w p) :
        dist (f x) (f y) ≤ (1 + ε) * (dist x y + 2 * γ) := by
      apply le_trans (dist_triangle_right _ _ q)
      apply le_trans (add_le_add (hcompat x) (hcompat y))
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left ha hp.le
    rcases P.escape hγ x y hi with hn | hs'
    · apply hroute P.N Q.N hn
      intro z
      have hz := (show 0 ≤ dist z P.N from dist_nonneg)
      rw [P.north] at hz
      rw [Q.north, P.north, hf, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hs (nonneg_of_mul_nonneg_right hz P.pos)
    · apply hroute P.S Q.S hs'
      intro z
      have hz := (show 0 ≤ dist z P.S from dist_nonneg)
      rw [P.south] at hz
      rw [Q.south, P.south, hf, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hs (nonneg_of_mul_nonneg_right hz P.pos)
  linarith only [h, mul_le_mul_of_nonneg_left (P.bound x y) he.le]

theorem distortion (P : Polar X) (Q : Polar Y) (f : X ≃ Y) (hγ : 0 < γ) (he : 0 < ε)
    (hf : ∀ x, Q.angle (f x) = P.angle x)
    (hs : Q.scale ≤ (1 + ε) * P.scale) (hs' : P.scale ≤ (1 + ε) * Q.scale)
    (hb : InBandBound P f γ ε) (hb' : InBandBound Q f.symm γ ε) (x y : X) :
    |dist x y - dist (f x) (f y)| ≤ ε * π + (1 + ε) * (2 * γ) := by
  have hfi (z : Y) : P.angle (f.symm z) = Q.angle z := by
    rw [← hf, f.apply_symm_apply]
  refine abs_sub_le_iff.mpr ⟨?_, compare P Q f hγ he hf hs hb x y⟩
  simpa only [f.symm_apply_apply] using compare Q P f.symm hγ he hfi hs' hb' (f x) (f y)

/-- The actual Gromov–Hausdorff distance is at most half the distortion
of the full graph correspondence. -/
theorem gh_bound [Nonempty X] [Nonempty Y] [CompactSpace X] [CompactSpace Y]
    (P : Polar X) (Q : Polar Y) (f : X ≃ Y) (hγ : 0 < γ) (he : 0 < ε)
    (hf : ∀ x, Q.angle (f x) = P.angle x)
    (hs : Q.scale ≤ (1 + ε) * P.scale) (hs' : P.scale ≤ (1 + ε) * Q.scale)
    (hb : InBandBound P f γ ε) (hb' : InBandBound Q f.symm γ ε) :
    ghDist X Y ≤ ε * π / 2 + (1 + ε) * γ := by
  let g : ↥(Set.univ : Set X) → Y := fun x => f x
  have left (x : X) : ∃ y ∈ (univ : Set X), dist x y ≤ 0 :=
    ⟨x, mem_univ x, (dist_self x).le⟩
  have right (y : Y) : ∃ x : (univ : Set X), dist y (g x) ≤ 0 :=
    ⟨⟨f.symm y, mem_univ _⟩, by simp [g]⟩
  have h := ghDist_le_of_approx_subsets g left right
    (fun x y => distortion P Q f hγ he hf hs hs' hb hb' x y)
  linarith


/-! ## Comparing lengths from the two speed formulas -/

def speed (a w u v : ℝ) := Real.sqrt ((a * u) ^ 2 + (w * v) ^ 2)

theorem speed_compare {a b w r K : ℝ} (u v : ℝ) (hk : 0 < K)
    (hb : 0 ≤ b) (hr : 0 ≤ r) (h₁ : b ≤ K * a) (h₂ : r ≤ K * w) :
    speed b r u v ≤ K * speed a w u v := by
  have h₃ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb h₁ 2) (sq_nonneg u)
  have h₄ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr h₂ 2) (sq_nonneg v)
  unfold speed
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [mul_pow K, Real.sq_sqrt (by positivity)]
  linarith only [h₃,h₄]

/-- A common curve on the band, in identical angular coordinates. Its radial
coordinate and both velocity components are supplied as functions of time. -/
structure Trace where
  θ : ℝ → ℝ
  u : ℝ → ℝ
  v : ℝ → ℝ
  θcont : Continuous θ
  ucont : Continuous u
  vcont : Continuous v

def Trace.length (g : Trace) (a : ℝ) (w : ℝ → ℝ) :=
  ∫ t in (0 : ℝ)..1, speed a (w (g.θ t)) (g.u t) (g.v t)

theorem Trace.length_compare (g : Trace) {a b K : ℝ} {w r : ℝ → ℝ}
    (hw : Continuous w) (hr : Continuous r) (hk : 0 < K)
    (hb : 0 ≤ b) (h₁ : b ≤ K * a)
    (h₂ : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ r (g.θ t) ∧ r (g.θ t) ≤ K * w (g.θ t)) :
    g.length b r ≤ K * g.length a w := by
  have hc (d : ℝ) (z : ℝ → ℝ) (hz : Continuous z) :
      Continuous (fun t => speed d (z (g.θ t)) (g.u t) (g.v t)) :=
    (((continuous_const.mul g.ucont).pow 2).add
      (((hz.comp g.θcont).mul g.vcont).pow 2)).sqrt
  unfold Trace.length
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on zero_le_one
    ((hc b r hr).intervalIntegrable _ _)
    ((continuous_const.mul (hc a w hw)).intervalIntegrable _ _)
    (fun t ht => speed_compare _ _ hk hb (h₂ t ht).1 h₁ (h₂ t ht).2)

/-- Geometric input. If all points between x and y are in a regular region U,
a minimizing geodesic has a trace in the two coordinates. Its length in the
source is exactly d(x,y). Its transfer to the target is an available curve,
with the other speed formula. We permit U to exclude the entire varying cap. -/
def Transfer (P : Polar X) (Q : Polar Y) (f : X → Y) (U : Set ℝ) (w r : ℝ → ℝ) : Prop :=
  ∀ x y, (∀ z, Between x y z → P.angle z ∈ U) →
    ∃ g : Trace, (∀ t ∈ Icc (0 : ℝ) 1, ∃ z, Between x y z ∧ g.θ t = P.angle z) ∧
      dist x y = g.length P.scale w ∧ dist (f x) (f y) ≤ g.length Q.scale r

theorem inBand_of_transfer {P : Polar X} {Q : Polar Y} {f : X → Y} {U : Set ℝ}
    {w r : ℝ → ℝ} (h : Transfer P Q f U w r) (hw : Continuous w) (hr : Continuous r)
    (he : 0 < ε) (h₁ : Q.scale ≤ (1 + ε) * P.scale)
    (h₂ : ∀ θ ∈ band γ, θ ∈ U ∧ 0 ≤ r θ ∧ r θ ≤ (1 + ε) * w θ) :
    InBandBound P f γ ε := by
  intro x y hi
  obtain ⟨g, hg, heq, hle⟩ := h x y (fun z hz => (h₂ _ (hi z hz)).1)
  rw [heq]
  apply hle.trans
  apply g.length_compare hw hr (by positivity) Q.pos.le h₁
  intro t ht
  obtain ⟨z, hz, hθ⟩ := hg t ht
  rw [hθ]
  exact (h₂ _ (hi z hz)).2


/-! ## Uniform control of the actual radius on fixed bands -/

open Blend Sine

def radius (c k a θ : ℝ) : ℝ := w (F c) k a (θ / k)
def link (c θ : ℝ) : ℝ := c * sin θ

/-- The first angular transition is over before q exceeds T. On the
reflected branch the angular metric is already round. -/
def roundRegion (k a T : ℝ) : Set ℝ := {θ | θ ∈ Ioo 0 π ∧ T < q k a (θ / k)}

theorem radius_cont (c k a : ℝ) : Continuous (radius c k a) :=
  (Sine.smooth (smooth_F c) k a).continuous.comp (continuous_id.div_const k)

theorem link_cont (c : ℝ) : Continuous (link c) := continuous_const.mul continuous_sin

theorem band_sin (hγ : 0 < γ) {θ : ℝ} (h : θ ∈ band γ) : sin γ ≤ sin θ := by
  have hn : -(π / 2) ≤ γ := by linarith [pi_pos]
  rcases le_total θ (π / 2) with ha | ha
  · exact sin_le_sin_of_le_of_le_pi_div_two hn ha h.1
  · rw [← sin_pi_sub θ]
    exact sin_le_sin_of_le_of_le_pi_div_two hn (by linarith) (by linarith [h.2])

variable {c k a T θ : ℝ}

/-- The lower bound uses the linear summand in F. -/
theorem radius_lower (hc' : c < 1) (hk : 0 < k) (ha : 0 < a)
    (hθ : θ ∈ Ioo 0 π) : link c θ / k ≤ radius c k a θ := by
  have hs := div_pos hθ.1 hk
  have hs' := (div_lt_div_iff_of_pos_right hk).mpr hθ.2
  have ht := q_pos hk ha hs hs'
  have hh : c ≤ F c (q k a (θ / k)) / q k a (θ / k) := by
    rw [le_div_iff₀ ht, F]
    exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hc'.le) (CapProfile.f_pos ht).le)
  rw [radius, OneProfile.scaled_radius c hk ha hs hs', mul_div_cancel₀ _ hk.ne', link,
    mul_div_assoc, mul_comm c]
  exact mul_le_mul_of_nonneg_left hh (div_pos (sin_pos_of_pos_of_lt_pi hθ.1 hθ.2) hk).le

/-- The common tolerance on radii and radial scales used in both directions. -/
def Fits (c k a T γ ε : ℝ) : Prop :=
  k ≤ 1 + ε ∧ ∀ θ ∈ band γ, θ ∈ roundRegion k a T ∧
    0 < link c θ ∧ 0 < radius c k a θ ∧
    link c θ ≤ (1 + ε) * radius c k a θ ∧ radius c k a θ ≤ (1 + ε) * link c θ

variable {I : Type*} {l : Filter I} {ks ascale : I → ℝ}

/-- This is uniform on the whole band. It is stronger than convergence at
every fixed angular coordinate. It also locates the band in the round region. -/
theorem eventually_fits (T : ℝ) (hc : 0 < c) (hc' : c < 1)
    (hγ : 0 < γ) (hγ' : γ < π / 2) (he : 0 < ε)
    (hk : Tendsto ks l (𝓝 1)) (ha : Tendsto ascale l (𝓝 0))
    (hk' : ∀ i, 1 ≤ ks i) (ha' : ∀ i, 0 < ascale i) :
    ∀ᶠ i in l, Fits c (ks i) (ascale i) T γ ε := by
  have hk₀ (i : I) : 0 < ks i := zero_lt_one.trans_le (hk' i)
  have hm : Tendsto (fun i => ks i * ascale i) l (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using hk.mul ha, ?_⟩
    exact Eventually.of_forall fun i => mul_pos (hk₀ i) (ha' i)
  have hs := sin_pos_of_pos_of_lt_pi hγ (by linarith)
  have hq := (tendsto_inv_nhdsGT_zero.comp hm).const_mul_atTop hs
  have htol : c < (1 + ε) * c := by nlinarith
  obtain ⟨M, hM⟩ := eventually_atTop.mp ((scale_limit c).eventually_lt_const htol)
  filter_upwards [hk.eventually_lt_const (show (1 : ℝ) < 1 + ε by linarith),
    hq.eventually (eventually_gt_atTop (max T M))] with i hi hlarge
  refine ⟨hi.le, ?_⟩
  intro θ hθ
  have hb : θ ∈ Ioo 0 π := ⟨hγ.trans_le hθ.1, by linarith [hθ.2]⟩
  have hk₁ := hk₀ i
  have hq' : max T M < q (ks i) (ascale i) (θ / ks i) := by
    unfold q
    rw [mul_div_cancel₀ _ hk₁.ne', div_eq_mul_inv]
    exact lt_of_lt_of_le hlarge (mul_le_mul_of_nonneg_right (band_sin hγ hθ)
      (inv_pos.mpr (mul_pos hk₁ (ha' i))).le)
  have hl : 0 < link c θ := mul_pos hc (sin_pos_of_pos_of_lt_pi hb.1 hb.2)
  have hlo := radius_lower hc' hk₁ (ha' i) hb
  have hw := (div_pos hl hk₁).trans_le hlo
  refine ⟨⟨hb,(le_max_left T M).trans_lt hq'⟩, hl, hw, ?_, ?_⟩
  · exact ((div_le_iff₀ hk₁).mp hlo).trans
      (by rw [mul_comm (1 + ε)]; exact mul_le_mul_of_nonneg_left hi.le hw.le)
  · have hsc := (hM _ ((le_max_right T M).trans hq'.le)).le
    have hsin := sin_pos_of_pos_of_lt_pi hb.1 hb.2
    rw [radius, OneProfile.scaled_radius c hk₁ (ha' i) (div_pos hb.1 hk₁)
      ((div_lt_div_iff_of_pos_right hk₁).mpr hb.2), mul_div_cancel₀ _ hk₁.ne']
    calc
      _ ≤ sin θ / ks i * ((1 + ε) * c) :=
        mul_le_mul_of_nonneg_left hsc (div_pos hsin hk₁).le
      _ ≤ sin θ * ((1 + ε) * c) :=
        mul_le_mul_of_nonneg_right (div_le_self hsin.le (hk' i)) (by positivity)
      _ = (1 + ε) * link c θ := by unfold link; ring


/-! ## Application to each common angular marking -/

/-- The correspondence is the graph of the common-angle bijection in label y.
The last two fields are standard minimizing-curve and length facts to be
verified for the two concrete spaces. They contain no comparison estimates. -/
structure Pairing (X Y : Type*) [MetricSpace X] [MetricSpace Y] (c k a T : ℝ) where
  P : Polar X
  Q : Polar Y
  f : X ≃ Y
  angle_eq : ∀ x, Q.angle (f x) = P.angle x
  approx_scale : P.scale = 1 / k
  limit_scale : Q.scale = 1
  forward : Transfer P Q f (roundRegion k a T) (radius c k a) (link c)
  reverse : Transfer Q P f.symm (roundRegion k a T) (link c) (radius c k a)

variable [Nonempty X] [Nonempty Y] [CompactSpace X] [CompactSpace Y]

theorem gh_of_fits (D : Pairing X Y c k a T) (hk : 1 ≤ k)
    (hγ : 0 < γ) (he : 0 < ε) (h : Fits c k a T γ ε) :
    ghDist X Y ≤ ε * π / 2 + (1 + ε) * γ := by
  have hs : D.Q.scale ≤ (1 + ε) * D.P.scale := by
    rw [D.approx_scale, D.limit_scale, ← mul_div_assoc, mul_one,
      le_div_iff₀ (zero_lt_one.trans_le hk), one_mul]
    exact h.1
  have hs' : D.P.scale ≤ (1 + ε) * D.Q.scale := by
    rw [D.limit_scale, mul_one]
    exact D.P.le_one.trans (by linarith)
  apply gh_bound D.P D.Q D.f hγ he D.angle_eq hs hs'
  · apply inBand_of_transfer D.forward (radius_cont _ _ _) (link_cont _) he hs
    intro θ hθ
    obtain ⟨hu, hl, _, hw, _⟩ := h.2 θ hθ
    exact ⟨hu, hl.le, hw⟩
  · apply inBand_of_transfer D.reverse (link_cont _) (radius_cont _ _ _) he hs'
    intro θ hθ
    obtain ⟨hu, _, hr, _, hw⟩ := h.2 θ hθ
    exact ⟨hu, hr.le, hw⟩

variable {Xs : I → Type*} [∀ i, MetricSpace (Xs i)]
  [∀ i, Nonempty (Xs i)] [∀ i, CompactSpace (Xs i)]

/-- No fixed smooth structure is required among the spaces Xs i. -/
theorem gh_tendsto (hc : 0 < c) (hc' : c < 1)
    (hk : Tendsto ks l (𝓝 1)) (ha : Tendsto ascale l (𝓝 0))
    (hk' : ∀ i, 1 ≤ ks i) (ha' : ∀ i, 0 < ascale i)
    (D : ∀ i, Pairing (Xs i) Y c (ks i) (ascale i) T) :
    Tendsto (fun i => ghDist (Xs i) Y) l (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  let ε := δ / π
  have he : 0 < ε := div_pos hδ pi_pos
  obtain ⟨γ, hγ, hγ'⟩ := exists_between
    (lt_min (show 0 < π / 2 by positivity) (show 0 < δ / 2 / (1 + ε) by positivity))
  obtain ⟨hγ₁, hγ₂⟩ := lt_min_iff.mp hγ'
  have he' : ε * π = δ := div_mul_cancel₀ _ pi_pos.ne'
  have hsmall := (lt_div_iff₀ (by positivity : 0 < 1 + ε)).mp hγ₂
  filter_upwards [eventually_fits T hc hc' hγ hγ₁ he hk ha hk' ha'] with i hi
  have hn : 0 ≤ ghDist (Xs i) Y := dist_nonneg
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hn]
  exact (gh_of_fits (D i) (hk' i) hγ he hi).trans_lt (by linarith)

theorem space_tendsto (hc : 0 < c) (hc' : c < 1)
    (hk : Tendsto ks l (𝓝 1)) (ha : Tendsto ascale l (𝓝 0))
    (hk' : ∀ i, 1 ≤ ks i) (ha' : ∀ i, 0 < ascale i)
    (D : ∀ i, Pairing (Xs i) Y c (ks i) (ascale i) T) :
    Tendsto (fun i => toGHSpace (Xs i)) l (𝓝 (toGHSpace Y)) :=
  tendsto_iff_dist_tendsto_zero.mpr (gh_tendsto hc hc' hk ha hk' ha' D)

/-! ## Noncollapse from a single round subband in dimension seven -/

def volumeFloor (A c : ℝ) := A * ((π / 4) * ((c * sin (π / 4) / 2) ^ 6 / 2))

theorem volumeFloor_pos {A : ℝ} (hA : 0 < A) (hc : 0 < c) : 0 < volumeFloor A c := by
  have hs := sin_pos_of_pos_of_lt_pi (show 0 < π / 4 by positivity) (by linarith [pi_pos])
  unfold volumeFloor
  positivity

/-- A is the volume of the unit angular sphere. The factor 1/k is from
the meridian element ds = dθ/k. -/
theorem volume_lower {A : ℝ} (hA : 0 < A) (hc : 0 < c) (hc' : c < 1) (hk : 0 < k)
    (hk' : k ≤ 2) (ha : 0 < a) :
    volumeFloor A c ≤ A * (∫ θ in π / 4..π / 2, (radius c k a θ) ^ 6 / k) := by
  apply mul_le_mul_of_nonneg_left _ hA.le
  let m := c * sin (π / 4) / 2
  have hs := sin_pos_of_pos_of_lt_pi (show 0 < π / 4 by positivity) (by linarith [pi_pos])
  have hm : 0 < m := by unfold m; positivity
  have h₁ : (π / 4) * (m ^ 6 / 2) = ∫ _ in π / 4..π / 2, m ^ 6 / 2 := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [h₁]
  apply intervalIntegral.integral_mono_on (by linarith [pi_pos]) intervalIntegrable_const
    (((radius_cont c k a).pow 6).div_const k |>.intervalIntegrable _ _)
  intro θ hθ
  have hθ' : θ ∈ Ioo 0 π :=
    ⟨by linarith [hθ.1, pi_pos], by linarith [hθ.2, pi_pos]⟩
  have hb : m ≤ radius c k a θ := by
    apply le_trans _ (radius_lower hc' hk ha hθ')
    exact div_le_div₀ (mul_nonneg hc.le (sin_pos_of_pos_of_lt_pi hθ'.1 hθ'.2).le)
      (mul_le_mul_of_nonneg_left
        (sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) hθ.2 hθ.1) hc.le) hk hk'
  exact div_le_div₀ (by positivity) (pow_le_pow_left₀ hm.le hb 6) hk hk'

/-- The only volume hypothesis is the polar integration lower bound on the
central subband when it is round. No positive lower bound is assumed. -/
theorem noncollapse {A : ℝ} (hA : 0 < A) (hc : 0 < c) (hc' : c < 1)
    (hk : Tendsto ks l (𝓝 1)) (ha : Tendsto ascale l (𝓝 0))
    (hk' : ∀ i, 1 ≤ ks i) (ha' : ∀ i, 0 < ascale i)
    (vol : I → ℝ) (hv : ∀ i, Icc (π / 4) (π / 2) ⊆ roundRegion (ks i) (ascale i) T →
      A * (∫ θ in π / 4..π / 2, (radius c (ks i) (ascale i) θ) ^ 6 / ks i) ≤ vol i) :
    ∃ b > (0 : ℝ), ∀ᶠ i in l, b ≤ vol i := by
  refine ⟨volumeFloor A c, volumeFloor_pos hA hc, ?_⟩
  filter_upwards [eventually_fits T hc hc' (show 0 < π / 4 by positivity)
    (by linarith [pi_pos]) zero_lt_one hk ha hk' ha'] with i hi
  refine (volume_lower hA hc hc' (zero_lt_one.trans_le (hk' i))
    (by linarith [hi.1]) (ha' i)).trans (hv i ?_)
  intro θ hθ
  exact (hi.2 θ ⟨hθ.1, by linarith [pi_pos, hθ.2]⟩).1

#print axioms via_pole
#print axioms Polar.escape
#print axioms distortion
#print axioms gh_bound
#print axioms Trace.length_compare
#print axioms inBand_of_transfer
#print axioms radius_lower
#print axioms eventually_fits
#print axioms gh_of_fits
#print axioms gh_tendsto
#print axioms space_tendsto
#print axioms volume_lower
#print axioms noncollapse

end Diameter.BandLimit
