import Formal.EndCheckReturn
import Formal.EndCheckCurvature
import Formal.Marking

/-!
# Pole calculation for simultaneous rounding and marking

Let s be the original inward distance and b > 0 the constant slope
of the inward round angle near that pole. The new meridian speed is
d = 1 - u + u b. The new radius is (1-u) f(s) + u sin(b s).
Dividing by d gives a convex combination of two unit-speed profiles.
We verify this identity, joint smoothness in fixed Cartesian coordinates,
and the curvature tensor at the center in the new arclength coordinates.
-/
noncomputable section
open Real Set Filter Topology
open scoped ContDiff RealInnerProductSpace
namespace Diameter.EndCheck.Affine
open Return
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f g : ℝ → ℝ} {b u : ℝ}

def speed (b u : ℝ) := 1 - u + u*b
def weight (b u : ℝ) := u*b / speed b u
def normalized (f : ℝ → ℝ) (b u : ℝ) := path (weight b u) f (roundProfile (π/b))

theorem speed_pos (hb : 0 < b) (hu : u ∈ Icc (0:ℝ) 1) : 0 < speed b u := by
  rcases hu.2.eq_or_lt with h|h
  · simpa [speed,h] using hb
  exact add_pos_of_pos_of_nonneg (sub_pos.mpr h) (mul_nonneg hu.1 hb.le)

theorem weight_mem (hb : 0 < b) (hu : u ∈ Icc (0:ℝ) 1) :
    weight b u ∈ Icc (0:ℝ) 1 := by
  have h := speed_pos hb hu
  exact ⟨div_nonneg (mul_nonneg hu.1 hb.le) h.le,
    (div_le_iff₀ h).mpr (by unfold speed; linarith [hu.2])⟩

theorem normalized_pole (hf : ContDiff ℝ ∞ f) (hp : Pole f)
    (hb : 0 < b) (hu : u ∈ Icc (0:ℝ) 1) : Pole (normalized f b u) :=
  path_pole hf (round_smooth _) (weight_mem hb hu).1 (weight_mem hb hu).2 hp
    (round_pole (div_pos pi_pos hb))

theorem normalized_smooth (hf : ContDiff ℝ ∞ f) (b u : ℝ) :
    ContDiff ℝ ∞ (normalized f b u) :=
  (path_smooth hf (round_smooth _)).comp (contDiff_const.prodMk contDiff_id)

theorem normalized_radius (f : ℝ → ℝ) (hb : 0 < b) (hu : u ∈ Icc (0:ℝ) 1) (s : ℝ) :
    speed b u * normalized f b u s = (1-u)*f s + u*sin (b*s) := by
  have h := speed_pos hb hu
  have hπ := pi_pos
  have hx : π / (π/b) = b := by field_simp
  simp only [normalized,path,blend,weight,roundProfile,hx]
  field_simp
  unfold speed
  ring

theorem normalized_third (hf : ContDiff ℝ ∞ f) (hb : 0 < b) (hu : u ∈ Icc (0:ℝ) 1) :
    -deriv (deriv (deriv (normalized f b u))) 0 =
      ((1-u) * (-deriv (deriv (deriv f)) 0) + u*b^3) / speed b u := by
  have h := speed_pos hb hu
  have hπ := pi_pos
  have hx : π / (π/b) = b := by field_simp
  rw [normalized,(path_derivatives hf (round_smooth _) _).2.2,
    (round_derivs (div_pos pi_pos hb)).2.2]
  simp only [path,blend,weight,hx,mul_zero,cos_zero,mul_one]
  field_simp
  unfold speed
  ring

/-- The metric in the original Cartesian coordinates. -/
def fixed (f : ℝ → ℝ) (b u : ℝ) (z : E) : Form E :=
  (speed b u)^2 • cart (normalized f b u) z

set_option maxHeartbeats 1200000 in
theorem fixed_joint (hf : ContDiff ℝ ∞ f) (hp : Pole f)
    (hb : 0 < b) (hu : u ∈ Icc (0:ℝ) 1) (z : E) :
    ContDiffAt ℝ ∞ (fun p : ℝ × E => fixed f b p.1 p.2) (u,z) := by
  have hs : ContDiffAt ℝ ∞ (fun p : ℝ × E => speed b p.1) (u,z) :=
    (contDiffAt_const.sub contDiffAt_fst).add (contDiffAt_fst.mul contDiffAt_const)
  have hw : ContDiffAt ℝ ∞ (fun p : ℝ × E => weight b p.1) (u,z) :=
    (contDiffAt_fst.mul contDiffAt_const).div hs (speed_pos hb hu).ne'
  have hj := joint_metric (E := E) hf (round_smooth _) hp (round_pole (div_pos pi_pos hb))
  have hc := hj.comp_contDiffAt (u,z) (hw.prodMk contDiffAt_snd)
  exact (hs.pow 2).smul hc

theorem fixed_polar (hf : ContDiff ℝ ∞ f) (hp : Pole f)
    (hb : 0 < b) (hu : u ∈ Icc (0:ℝ) 1) {s : ℝ} (hs : 0 ≤ s)
    {y X Y : E} (hy : ‖y‖ = 1) (hx : ⟪y,X⟫ = 0) (hz : ⟪y,Y⟫ = 0) (a c : ℝ) :
    fixed f b u (s • y) (a • y + s • X) (c • y + s • Y) =
      (speed b u)^2 * (a*c) + ((1-u)*f s + u*sin (b*s))^2 * ⟪X,Y⟫ := by
  simp only [fixed,ContinuousLinearMap.smul_apply,smul_eq_mul,
    cart_polar (normalized_smooth hf b u) (normalized_pole hf hp hb hu) hs hy hx hz,
    ← normalized_radius f hb hu s]
  ring

def dilate (f : ℝ → ℝ) (a d x : ℝ) := a * f (x/d)

lemma dilate_deriv (hf : ContDiff ℝ ∞ f) (a d : ℝ) :
    deriv (dilate f a d) = dilate (deriv f) (a / d) d := by
  funext x
  have hd := ((contDiff_infty_iff_deriv.mp hf).1 (x/d)).hasDerivAt
  apply HasDerivAt.deriv
  refine ((hd.comp x ((hasDerivAt_id' x).div_const d)).const_mul a).congr_deriv ?_
  unfold dilate
  ring

def warp (f : ℝ → ℝ) (b u : ℝ) :=
  dilate (normalized f b u) (speed b u) (speed b u)

theorem warp_radius (f : ℝ → ℝ) (hb : 0 < b) (hu : u ∈ Icc (0:ℝ) 1) (s : ℝ) :
    warp f b u (speed b u * s) = (1-u)*f s + u*sin (b*s) := by
  rw [warp,dilate,mul_div_cancel_left₀ _ (speed_pos hb hu).ne']
  exact normalized_radius f hb hu s

theorem warp_smooth (hf : ContDiff ℝ ∞ f) (b u : ℝ) : ContDiff ℝ ∞ (warp f b u) :=
  contDiff_const.mul ((normalized_smooth hf b u).comp (contDiff_id.div_const _))

theorem warp_third (hf : ContDiff ℝ ∞ f) (hb : 0 < b) (hu : u ∈ Icc (0:ℝ) 1) :
    -deriv (deriv (deriv (warp f b u))) 0 =
      ((1-u) * (-deriv (deriv (deriv f)) 0) + u*b^3) / (speed b u)^3 := by
  have h := speed_pos hb hu
  have hn := normalized_smooth hf b u
  have hn' := (contDiff_infty_iff_deriv.mp hn).2
  have hn'' := (contDiff_infty_iff_deriv.mp hn').2
  rw [warp,dilate_deriv hn,dilate_deriv hn',dilate_deriv hn'',dilate,zero_div,
    ← mul_neg,normalized_third hf hb hu]
  field_simp

theorem warp_pole (hf : ContDiff ℝ ∞ f) (hp : Pole f)
    (hb : 0 < b) (hu : u ∈ Icc (0:ℝ) 1) : Pole (warp f b u) := by
  have h := speed_pos hb hu
  have hn := normalized_pole hf hp hb hu
  refine ⟨?_,?_,?_,?_⟩
  · have ht : Tendsto (fun x : ℝ => x / speed b u) (𝓝 0) (𝓝 0) := by
      simpa using (continuousAt_id (x := (0:ℝ))).tendsto.div_const (speed b u)
    filter_upwards [ht.eventually hn.1] with x hx
    rw [warp,dilate,dilate,neg_div,hx,mul_neg]
  · rw [warp,dilate,zero_div,hn.2.1,mul_zero]
  · rw [warp,dilate_deriv (normalized_smooth hf b u),dilate,zero_div,hn.2.2.1,
      div_self h.ne',mul_one]
  · apply neg_pos.mp
    rw [warp_third hf hb hu]
    apply div_pos _ (pow_pos h _)
    rcases hu.2.eq_or_lt with h1|h1
    · simp [h1,hb]
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr h1) (neg_pos.mpr hp.2.2.2))
        (mul_nonneg hu.1 (pow_nonneg hb.le _))

theorem tensor (hf : ContDiff ℝ ∞ f) (hp : Pole f)
    (hb : 0 < b) (hu : u ∈ Icc (0:ℝ) 1) (X Y Z W : E) :
    curvature (base (warp f b u)) X Y Z W =
      ((1-u) * (-deriv (deriv (deriv f)) 0) + u*b^3) / (speed b u)^3 *
      (⟪X,W⟫ * ⟪Y,Z⟫ - ⟪X,Z⟫ * ⟪Y,W⟫) := by
  rw [curvature_base (warp_smooth hf b u) (warp_pole hf hp hb hu),warp_third hf hb hu]

theorem positive (hf : ContDiff ℝ ∞ f) (hp : Pole f)
    (hb : 0 < b) (hu : u ∈ Icc (0:ℝ) 1) {X Y : E}
    (hXY : 0 < ⟪X,X⟫ * ⟪Y,Y⟫ - ⟪X,Y⟫ * ⟪Y,X⟫) :
    0 < curvature (base (warp f b u)) X Y Y X := by
  have hw := warp_pole hf hp hb hu
  rw [curvature_base (warp_smooth hf b u) hw]
  exact mul_pos (neg_pos.mpr hw.2.2.2) hXY

#print axioms fixed_joint
#print axioms fixed_polar
#print axioms tensor
#print axioms positive
end Diameter.EndCheck.Affine
