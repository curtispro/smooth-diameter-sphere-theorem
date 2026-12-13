import Formal.StereoBase
import Formal.TwistReturn

/-! # Direct interpolation of the two eigenvalues of the fixed meridian frame -/
open Set Real
open scoped ContDiff RealInnerProductSpace
noncomputable section
namespace Diameter.Stereo
open TwistMark TwistMetric MetricPath
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 4096
variable {L ε A : ℝ} {f w : ℝ → ℝ} {x : Space}
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def linearFrame (b : TwistMetric.Base) (u : ℝ) (x : Space) : Op :=
  (1-u) • b.W x + u • ContinuousLinearMap.id ℝ Space

def direct (b : TwistMetric.Base) (u : ℝ) (x : Space) : MarkedDouble.Bilin Space :=
  ExplicitDisk.pull (innerSL ℝ) (linearFrame b u x)

lemma direct_apply (b : TwistMetric.Base) (u : ℝ) (x X Y : Space) :
    direct b u x X Y = ⟪linearFrame b u x X,linearFrame b u x Y⟫ := rfl

lemma d0 (b : TwistMetric.Base) : direct b 0 = b.underlying := by
  ext x X Y
  rw [direct_apply,Base.underlying_apply]
  simp [linearFrame]

lemma d1 (b : TwistMetric.Base) : direct b 1 = MetricPath.round := by
  ext x X Y
  rw [direct_apply]
  change ⟪linearFrame b 1 x X,linearFrame b 1 x Y⟫ = ⟪X,Y⟫
  simp [linearFrame]

lemma direct_smooth (b : TwistMetric.Base) (u : ℝ) (hx : ‖x‖ = 1) :
    ContDiffAt ℝ ∞ (Function.uncurry (direct b)) (u,x) := by
  have hw : ContDiffAt ℝ ∞ (fun z : ℝ × Space => b.W z.2) (u,x) :=
    (b.smoothW _ hx).comp (u,x) contDiffAt_snd
  have hm : ContDiffAt ℝ ∞ (Function.uncurry (linearFrame b)) (u,x) :=
    ((contDiffAt_const.sub contDiffAt_fst).smul hw).add (contDiffAt_fst.smul contDiffAt_const)
  exact pull_smooth (q := fun _ => innerSL ℝ) contDiffAt_const hm

private lemma linpos {u a : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (ha : 0 < a) :
    0 < (1-u)*a+u := by
  rcases eq_or_lt_of_le hu.1 with h|h
  · simpa [← h] using ha
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hu.2) ha.le) h

variable (G : Splice.Good L ε A f w) (he : 0 < ε)

lemma linear_ne {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hx : ‖x‖ = 1) {X : Space} (hX : X ≠ 0) :
    linearFrame (base G he) u x X ≠ 0 := by
  change (1-u) • W G.room f x X + u • X ≠ 0
  rw [W,dir_eq hx,rawW]
  split
  next hp =>
    intro hh
    have ht := congrArg (fun z => ⟪v x,z⟫) hh
    simp only [inner_add_right,real_inner_smul_right,meridian G hx hp,inner_zero_right] at ht
    have ha : ((1-u)*slope G.room (t x)+u)*⟪v x,X⟫ = 0 := by linarith
    have ho := (mul_eq_zero.mp ha).resolve_left (linpos hu (slope_pos _ _)).ne'
    rw [angular G ho,smul_smul,← add_smul] at hh
    exact hX ((smul_eq_zero.mp hh).resolve_left (linpos hu (breadth_pos G (norm_nonneg _))).ne')
  · rw [ContinuousLinearMap.id_apply,← add_smul,sub_add_cancel,one_smul]
    exact hX

theorem direct_route (hc : ∀ u ∈ Icc (0:ℝ) 1, Curved V (direct (base G he) u)) :
    Route V (base G he).underlying MetricPath.round := by
  refine ⟨direct (base G he),by rw [d0]; exact Same.refl _,by rw [d1]; exact Same.refl _,?_⟩
  intro u hu
  refine ⟨⟨?_,?_,hc u hu⟩, fun _ hx => direct_smooth _ _ hx⟩
  · intro x X hx _ hX
    rw [direct_apply,real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr (linear_ne G he hu hx hX))
  · intro x X Y _ _ _
    rw [direct_apply,direct_apply,real_inner_comm]

#print axioms direct_route
end Diameter.Stereo
