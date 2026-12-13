import Formal.SouthCheckCompact
import Formal.SouthCheckGauge

/-! The compressed gauge on the closed round southern cap, with
the same scale and profiles for every connection parameter. -/
open scoped RealInnerProductSpace Quaternion ContDiff
open Topology Filter Set
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000
namespace Diameter.SouthCheck
open CapKoszul
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def capData {a : ℝ} (ha : 0 < a) (s : Params E) (hs : s ∈ values) : Fields E Vertical :=
  atCenter (potential a s) (-s.2.1.2.re) s.2.2.2 (fixed_index (potential_smooth ha s hs))

def PositiveCap (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {a : ℝ} (ha : 0 < a) (e A : ℝ) : Prop :=
      ∀ s : Params E, ∀ hs : s ∈ values, ∀ (x y : E) (u v : Vertical),
        ‖x‖^2+‖u‖^2 = 1 → ‖y‖^2+‖v‖^2 = 1 →
          ⟪x,y⟫ + ⟪u,v⟫ = 0 →
          0 < curv ((capData ha s hs).frame e A) (x,u) (y,v) (x,u) (y,v)

/-- The input a is the cutoff defining the compressed gauge.
For example one can take a = 1 − cos(π/6). The norm, curvature and
derivative bounds, metric profile and frame tensors are not inputs.
The interpretation of these jets via normalized horizontal lifts and
vertical fundamental fields is described in the accompanying paper. -/
theorem threshold [FiniteDimensional ℝ E] {a : ℝ} (ha : 0 < a) :
    ∃ A c : ℝ, 0 < A ∧ 0 < c ∧ ∀ e ∈ Ioo 0 c, e < 1/4 ∧ e*A < 1/4 ∧ PositiveCap E ha e A := by
  exact family compact_values (potential (E:=E) a) (potential_smooth ha)
    (fun s => -s.2.1.2.re) (fun s => s.2.2.2)
    (fun _ hs => ⟨hs.2.1.2.1,hs.2.1.2.2,mem_closedBall_zero_iff.mp hs.2.2.2⟩)

theorem compressed [FiniteDimensional ℝ E] {a : ℝ} (ha : 0 < a) :
    ∃ A e L : ℝ, ∃ F w : ℝ → ℝ, 0 < A ∧ 0 < e ∧ e < 1/4 ∧ e*A < 1/4 ∧
      Splice.Good L e A F w ∧ PathEstimates.Cover L e A F w ∧ DoubleWarp.ProductStages L F w ∧
      PositiveCap E ha e A := by
  obtain ⟨A,c,hA,hc,h⟩ := threshold (E:=E) ha
  obtain ⟨e,L,F,w,he,hec,he1,heA,g,hp⟩ := DoubleWarp.choose_global hA hc
  exact ⟨A,e,L,F,w,hA,he,he1,heA,g,PathEstimates.cover g,hp,(h e ⟨he,hec⟩).2.2⟩

#print axioms threshold
#print axioms compressed
end Diameter.SouthCheck
