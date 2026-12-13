import Formal.TwistFiber
import Formal.StereoBase
import Formal.TwistReturn

/-! Equivariance of the full ambient meridian / angular frame and invariance
of the radius with respect to simultaneous constant quaternion conjugation.
The statements hold even on the omitted stereographic ray. -/
noncomputable section
open Real
open scoped Quaternion ContDiff RealInnerProductSpace
namespace Diameter.Stereo
open TwistMark TwistNorth TwistMetric
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 400000

variable {L ε A : ℝ} {f w : ℝ → ℝ} {q : ℍ} (hq : ‖q‖ = 1)
lemma isom_N : isom hq N = N := by
  have h : ‖isom hq N - N‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, (isom hq).norm_map,action_axis,real_inner_self_eq_norm_sq]
    ring
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h))

lemma isom_lat (x : Space) : lat (isom hq x) = lat x := by
  rw [lat,lat,action_axis]

lemma isom_v (x : Space) : v (isom hq x) = isom hq (v x) := by
  rw [v,v,map_sub,map_smul,isom_N,action_axis]

lemma isom_t (x : Space) : t (isom hq x) = t x := by
  rw [t,t,stereo,stereo,isom_lat,isom_v,← map_smul,(isom hq).norm_map]

variable (hL : π/2 < L)
lemma isom_along (x X : Space) :
    along hL f (isom hq x) (isom hq X) = isom hq (along hL f x X) := by
  change breadth hL f (t (isom hq x)) • isom hq X +
    adjust hL f (t (isom hq x)) • (⟪v (isom hq x),isom hq X⟫ • v (isom hq x)) =
    isom hq (breadth hL f (t x) • X + adjust hL f (t x) • (⟪v x,X⟫ • v x))
  rw [isom_t,isom_v,(isom hq).inner_map_map,map_add,map_smul,map_smul,map_smul]

lemma isom_dir (x : Space) :
    MarkedDouble.dir (isom hq x) = isom hq (MarkedDouble.dir x) := by
  rw [MarkedDouble.dir,MarkedDouble.dir,map_smul,(isom hq).norm_map]

lemma isom_W (x X : Space) :
    W hL f (isom hq x) (isom hq X) = isom hq (W hL f x X) := by
  rw [W,W,isom_dir,rawW,rawW,isom_lat]
  split
  · exact isom_along hq hL _ _
  · rfl

lemma isom_rad (x : Space) :
    rad hL ε A w (isom hq x) = rad hL ε A w x := by
  rw [rad,rad,isom_dir,rawR,rawR,isom_lat,isom_t]

theorem conjugation_invariant {b : Base} (hW : b.W = W hL f) (hr : b.r = rad hL ε A w) :
    b.Invariant := by
  intro x _ q hq
  rw [hr,hW,isom_rad]
  exact ⟨rfl,fun X => by rw [isom_W,(isom hq).norm_map]⟩

theorem base_invariant (G : Splice.Good L ε A f w) (he : 0 < ε) :
    (base G he).Invariant :=
  conjugation_invariant (ε := ε) (A := A) (f := f) (w := w) G.room rfl rfl

theorem raised_invariant (G : Splice.Good L ε A f w) (he : 0 < ε) (s : ℝ) (hs : 0 ≤ s) :
    ((base G he).raiseRadius s hs).Invariant := by
  intro x hx v hv
  obtain ⟨hr,hW⟩ := base_invariant G he x hx v hv
  exact ⟨congrArg (· + s) hr,hW⟩

#print axioms base_invariant
#print axioms raised_invariant
end Diameter.Stereo
