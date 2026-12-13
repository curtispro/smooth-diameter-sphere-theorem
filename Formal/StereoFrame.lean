import Formal.StereoScale
import Formal.TwistMetric
import Formal.TwistNorth

/-!
# Explicit invertible frame on the seven-dimensional ambient space
For a unit x, v x is the tangential projection of the north axis.
The rank-one correction gives the meridian and angular scales separately.
-/
noncomputable section
open Real Filter Topology Set
open scoped ContDiff RealInnerProductSpace
namespace Diameter.Stereo
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2000000
open TwistMark TwistNorth TwistMetric Compression EndCheck
variable {L ε A : ℝ} {f w : ℝ → ℝ} {x : Space}

def lat (x : Space) := 1 + ⟪x,N⟫
def v (x : Space) := N - ⟪x,N⟫ • x
def stereo (x : Space) := (lat x)⁻¹ • v x
def t (x : Space) := ‖stereo x‖

lemma lat_unit (hx : ‖x‖ = 1) : 0 ≤ lat x := by
  have hb := abs_real_inner_le_norm x N
  rw [hx,TwistNorth.unit,one_mul] at hb
  unfold lat
  linarith [(abs_le.mp hb).1]

lemma v_sq (hx : ‖x‖ = 1) : ⟪v x,v x⟫ = lat x * (2-lat x) := by
  rw [v,inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_right, real_inner_smul_left,
    real_inner_self_eq_norm_sq,TwistNorth.unit,real_inner_self_eq_norm_sq,hx,real_inner_comm x N]
  unfold lat; ring

lemma ratio (hx : ‖x‖ = 1) (hp : 0 < lat x) : t x ^ 2 = (2-lat x)/lat x := by
  rw [t, ← real_inner_self_eq_norm_sq, stereo, real_inner_smul_left, real_inner_smul_right,
    v_sq hx]
  field_simp

lemma same_t {y : Space} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (he : lat x = lat y) (hp : 0 < lat x) : t x = t y := by
  have hh : t x ^ 2 = t y ^ 2 := by rw [ratio hx hp,ratio hy (he ▸ hp),he]
  unfold t at *
  nlinarith [norm_nonneg (stereo x),norm_nonneg (stereo y)]

lemma lat_eq (hx : ‖x‖ = 1) (hp : 0 < lat x) : lat x = 1 - cos (theta (t x)) := by
  rw [height_theta,ratio hx hp]
  have h : 0 < 1+(2-lat x)/lat x := by rw [← ratio hx hp]; positivity
  rw [eq_div_iff h.ne']
  field_simp
  ring

lemma v_norm (hx : ‖x‖ = 1) (hp : 0 < lat x) : ⟪v x,v x⟫ = sin (theta (t x))^2 := by
  rw [v_sq hx,lat_eq hx hp]
  nlinarith [sin_sq_add_cos_sq (theta (t x))]

lemma lat_smooth : ContDiff ℝ ∞ lat := contDiff_const.add (contDiff_id.inner ℝ contDiff_const)
lemma v_smooth : ContDiff ℝ ∞ v :=
  contDiff_const.sub ((contDiff_id.inner ℝ contDiff_const).smul contDiff_id)

lemma stereo_smooth (hp : 0 < lat x) : ContDiffAt ℝ ∞ stereo x :=
  (lat_smooth.contDiffAt.inv hp.ne').smul v_smooth.contDiffAt

def along (hL : π/2 < L) (f : ℝ → ℝ) (x : Space) : Op :=
  (breadth hL f (t x)) • ContinuousLinearMap.id ℝ Space +
    adjust hL f (t x) • (innerSL ℝ (v x)).smulRight (v x)

def rawW (hL : π/2 < L) (f : ℝ → ℝ) (x : Space) : Op :=
  if 0 < lat x then along hL f x else ContinuousLinearMap.id ℝ Space

def rawR (hL : π/2 < L) (ε A : ℝ) (w : ℝ → ℝ) (x : Space) :=
  if 0 < lat x then num hL w (t x) else √ε * exp (ε*A*(1-lat x)/2)

def W (hL : π/2 < L) (f : ℝ → ℝ) (x : Space) := rawW hL f (MarkedDouble.dir x)
def rad (hL : π/2 < L) (ε A : ℝ) (w : ℝ → ℝ) (x : Space) :=
  rawR hL ε A w (MarkedDouble.dir x)

lemma dir_eq (hx : ‖x‖ = 1) : MarkedDouble.dir x = x := by
  rw [MarkedDouble.dir,hx,inv_one,one_smul]

lemma dir_smooth (hx : ‖x‖ = 1) : ContDiffAt ℝ ∞ MarkedDouble.dir x := by
  have hn := norm_ne_zero_iff.mp (hx.trans_ne one_ne_zero)
  have hd : ContDiffAt ℝ ∞ (fun x : Space => ‖x‖) x := contDiffAt_id.norm ℝ hn
  exact (hd.inv (norm_ne_zero_iff.mpr hn)).smul contDiffAt_id

variable (G : Splice.Good L ε A f w)
include G

lemma cap_frame (hx : ‖x‖ = 1) (hh : lat x ≤ a) :
    rawW G.room f x = ContinuousLinearMap.id ℝ Space ∧
    rawR G.room ε A w x = √ε * exp (ε*A*(1-lat x)/2) := by
  by_cases hp : 0 < lat x
  · have he := lat_eq hx hp
    have hc : theta (t x) ≤ π/6 := by
      by_contra! hc
      have hd := cos_lt_cos_of_nonneg_of_le_pi (by linarith [pi_pos] : 0 ≤ π/6)
        (theta_le (norm_nonneg _)) hc
      exact (not_le.mpr hd) (by unfold a capHeight at hh; change cos (π/6) ≤ cos (theta (t x)); linarith)
    obtain ⟨hb,ha,hr⟩ := cap G hc
    rw [rawW,rawR,if_pos hp,if_pos hp,hr,he]
    constructor
    · apply ContinuousLinearMap.ext; intro X
      change breadth G.room f (t x) • X + adjust G.room f (t x) • (⟪v x,X⟫ • v x) = X
      rw [hb,ha,one_smul,zero_smul,add_zero]
    simp
  · simp [rawW,rawR,hp]

lemma meridian (hx : ‖x‖ = 1) (hp : 0 < lat x) (X : Space) :
    ⟪v x,along G.room f x X⟫ = slope G.room (t x) * ⟪v x,X⟫ := by
  change ⟪v x,breadth G.room f (t x) • X +
      adjust G.room f (t x) • (⟪v x,X⟫ • v x)⟫ = _
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,real_inner_smul_right,
    v_norm hx hp,← adjust_spec G]
  ring

lemma angular {X : Space} (ho : ⟪v x,X⟫ = 0) :
    along G.room f x X = breadth G.room f (t x) • X := by
  change _ + adjust G.room f (t x) • (⟪v x,X⟫ • v x) = _
  rw [ho,zero_smul,smul_zero,add_zero];rfl

lemma invertible (hx : ‖x‖ = 1) : (W G.room f x).IsInvertible := by
  rw [W,dir_eq hx,rawW]
  split
  next hp =>
    have hin : Function.Injective (along G.room f x) := by
      intro X Y h
      have h0 : along G.room f x (X-Y) = 0 := by rw [map_sub,h,sub_self]
      have hm := meridian G hx hp (X-Y)
      rw [h0,inner_zero_right] at hm
      have h1 := (mul_eq_zero.mp hm.symm).resolve_left (slope_pos _ _).ne'
      rw [angular G h1] at h0
      exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_left
        (breadth_pos G (norm_nonneg _)).ne')
    exact ⟨(LinearEquiv.ofInjectiveEndo (along G.room f x).toLinearMap hin).toContinuousLinearEquiv,
      rfl⟩
  · exact ⟨ContinuousLinearEquiv.refl ℝ Space,rfl⟩

lemma positive (he : 0 < ε) (hx : ‖x‖ = 1) : 0 < rad G.room ε A w x := by
  rw [rad,dir_eq hx,rawR]
  split
  · exact G.positive _ (s_bounds _ (norm_nonneg _))
  · positivity

lemma invariant (hx : ‖x‖ = 1) :
    rad G.room ε A w (generator.σ x) = rad G.room ε A w x := by
  have hy := generator.norm_σ x hx
  have he : lat (generator.σ x) = lat x := by
    simpa only [latitude,lat] using preserve x hx
  rw [rad,rad,dir_eq hy,dir_eq hx,rawR,rawR,he]
  split
  next hp => rw [same_t hy hx he (he.symm ▸ hp)]
  · rfl

end Diameter.Stereo
