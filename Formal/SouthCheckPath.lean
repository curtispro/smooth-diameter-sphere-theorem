import Formal.SouthCheckRealized
import Formal.SouthCheckPull

/-! Restricting a genuine lifted curve to the local group chart. -/
noncomputable section
open Filter Topology
open scoped Quaternion RealInnerProductSpace ContDiff
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 180000
namespace Diameter.SouthCheck.Bundle
open Lift DoubleWarp
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
local notation "T" => E × Vertical

theorem project_unique {U W : ℍ} (hu : 0 < U.re) (hw : 0 < W.re)
    (hu' : ‖U‖ = 1) (hw' : ‖W‖ = 1) (h : project U = project W) : U = W := by
  have he : U.im = W.im := congrArg Subtype.val h
  have hi := congrArg (fun x : ℍ => x.imI) he
  have hj := congrArg (fun x : ℍ => x.imJ) he
  have hk := congrArg (fun x : ℍ => x.imK) he
  simp at hi hj hk
  refine Quaternion.ext U W ?_ hi hj hk
  have hu₁ := real_inner_self_eq_norm_sq U
  have hw₁ := real_inner_self_eq_norm_sq W
  simp [Quaternion.inner_def,hu',hw',hi,hj,hk] at hu₁ hw₁
  nlinarith

theorem re_pos {X : Type*} [TopologicalSpace X] {v : X → ℍ} {x : X}
    (hc : ContinuousAt v x) (h : v x = 1) :
    ∀ᶠ y in 𝓝 x, 0 < (v y).re := by
  have hd : ContinuousAt (fun y => (v y).re) x := Quaternion.continuous_re.continuousAt.comp hc
  exact hd.eventually (lt_mem_nhds (by simp [h]))

variable (B : E → One E Vertical) (z : ℝ) (g : E) (hb : ContDiffAt ℝ ∞ B 0)
  (e A : ℝ)
local notation "P" => atCenter B z g hb
local notation "R" => Round.radius P e A

def track (a : T) (t : ℝ) := proj (path B z g hb e A a t)

theorem track_zero (a : T) : track B z g hb e A a 0 = 0 := by
  have h : project 1 = 0 := by
    apply Subtype.ext
    change (1:ℍ).im = 0
    simp
  apply Prod.ext
  · exact line_zero _ _
  · change project (unitPath _ 0) = 0
    rw [unit_zero,h]

variable {v : E × Vertical → ℍ}

theorem track_velocity (h0 : v 0 = 1) (a : T) :
    HasDerivAt (track B z g hb e A a) (F B R v a 0) 0 := by
  have hd := proj.hasFDerivAt.comp_hasDerivAt 0 (velocity B z g hb e A a)
  change HasDerivAt _ (proj (moving B R 0 (v 0) a)) 0
  rw [h0]
  exact hd

theorem track_unit (h0 : v 0 = 1) (hv : ∀ᶠ q in 𝓝 0, Fiber v q)
    (hi : ∀ᶠ q in 𝓝 0, project (v q) = q.2) (a : T) :
    ∀ᶠ t in 𝓝 0, v (track B z g hb e A a t) = unitPath (direction B ((P).r e A) a) t := by
  have hc : Tendsto (track B z g hb e A a) (𝓝 0) (𝓝 0) :=
    track_zero B z g hb e A a ▸ (track_velocity B z g hb e A h0 a).continuousAt
  have hu := re_pos hv.self_of_nhds.1.continuousAt h0
  let b := direction B ((P).r e A) a
  filter_upwards [hc.eventually hu,hc.eventually hv,hc.eventually hi,
    re_pos (departure b).continuousAt (unit_zero b)] with t h₁ h₂ h₃ h₄
  exact project_unique h₁ h₄ h₂.2.1 (on_sphere _ _) h₃

#print axioms track_unit
end Diameter.SouthCheck.Bundle
