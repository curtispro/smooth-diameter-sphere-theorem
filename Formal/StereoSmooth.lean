import Formal.StereoFrame

/-! # Smoothness in the original ambient sphere coordinates -/
noncomputable section
open Real Filter Topology Set
open scoped ContDiff RealInnerProductSpace
namespace Diameter.Stereo
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2000000
open TwistMark TwistNorth TwistMetric Compression EndCheck MarkedDouble
variable {L ε A : ℝ} {f w : ℝ → ℝ} {x : Space}
variable (G : Splice.Good L ε A f w)
include G

lemma along_smooth (hp : 0 < lat x) : ContDiffAt ℝ ∞ (along G.room f) x := by
  have hb : ContDiffAt ℝ ∞ (fun z => breadth G.room f (t z)) x :=
    ((breadth_even G.room G.northPole.1).radial (E := Space)
      (breadth_smooth G.room G.smoothF)).contDiffAt.comp x (stereo_smooth hp)
  have ha : ContDiffAt ℝ ∞ (fun z => adjust G.room f (t z)) x :=
    ((adjust_even G.room G.northPole.1 G.smoothF).radial (E := Space)
      (adjust_smooth G.room G.smoothF)).contDiffAt.comp x (stereo_smooth hp)
  have hv : ContDiff ℝ ∞ (fun z => innerSL ℝ (v z)) :=
    (innerSL ℝ).contDiff.comp v_smooth
  exact (hb.smul contDiffAt_const).add (ha.smul (hv.smulRight v_smooth).contDiffAt)

lemma smooth (hx : ‖x‖ = 1) :
    ContDiffAt ℝ ∞ (W G.room f) x ∧ ContDiffAt ℝ ∞ (rad G.room ε A w) x := by
  have hd := dir_smooth hx
  have hc := (lat_smooth.contDiffAt.comp x hd).continuousAt
  by_cases hp : 0 < lat x
  · have hr : ContDiffAt ℝ ∞ (fun z => num G.room w (t z)) x :=
      ((num_even G.room G.northEven).radial (E := Space)
        (num_smooth G.room G.smoothW)).contDiffAt.comp x (stereo_smooth hp)
    have hp' : 0 < lat (dir x) := by rw [dir_eq hx]; exact hp
    have hs : ∀ᶠ z in 𝓝 x, 0 < lat (dir z) := hc.eventually (lt_mem_nhds hp')
    have hw : ContDiffAt ℝ ∞ (along G.room f ∘ dir) x :=
      (along_smooth G hp').comp x hd
    have hr' : ContDiffAt ℝ ∞ (fun z => num G.room w (t (dir z))) x := by
      have he : ContDiffAt ℝ ∞ (fun z => num G.room w (t z)) (dir x) := by rw [dir_eq hx]; exact hr
      exact he.comp x hd
    exact ⟨hw.congr_of_eventuallyEq (hs.mono fun _ h => if_pos h),
      hr'.congr_of_eventuallyEq (hs.mono fun _ h => if_pos h)⟩
  have hc' : lat (dir x) < a := by
    rw [dir_eq hx]
    exact (le_of_not_gt hp).trans_lt a_pos
  have ht : ∀ᶠ z in 𝓝 x, lat (dir z) < a := hc.eventually (gt_mem_nhds hc')
  have hn := eventually_ne_nhds (norm_ne_zero_iff.mp (hx.trans_ne one_ne_zero))
  have he : ∀ᶠ z in 𝓝 x, W G.room f z = ContinuousLinearMap.id ℝ Space ∧
      rad G.room ε A w z = √ε * exp (ε*A*(1-lat (dir z))/2) :=
    (ht.and hn).mono fun _ h => cap_frame G (norm_dir h.2) h.1.le
  have hv : ContDiffAt ℝ ∞ (fun z => √ε * exp (ε*A*(1-lat (dir z))/2)) x :=
    contDiffAt_const.mul ((contDiffAt_const.mul
      (contDiffAt_const.sub (lat_smooth.contDiffAt.comp x hd))).div_const _).exp
  exact ⟨contDiffAt_const.congr_of_eventuallyEq (he.mono fun _ h => h.1),
    hv.congr_of_eventuallyEq (he.mono fun _ h => h.2)⟩

#print axioms smooth
end Diameter.Stereo
