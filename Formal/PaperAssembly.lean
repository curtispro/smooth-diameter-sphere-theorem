import Formal.PaperFamily
import Formal.ExpTransfer
import Formal.DirectReturnMain
import Formal.QuotCheckInterior
import Formal.SouthCheckCap
import Formal.LongProfiles

/-! # The construction with one common set of profile witnesses

This file separates the local cap and pole estimates from the choice of
parameters. PaperTheorem supplies those estimates without hypotheses.
-/
noncomputable section
open Real Module Set
open scoped RealInnerProductSpace ContDiff
namespace Diameter.Paper
open TwistMark TwistMetric MarkedDouble MetricPath Stereo QuotCheck AngularProof
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 6000
abbrev Six := EuclideanSpace ℝ (Fin 6)

theorem dim6 : finrank ℝ Six = 6 := by simp [Six]
theorem dim7 : finrank ℝ Space = finrank ℝ Six + 1 := by rw [dim6,TwistMark.real_dimension]
theorem dim2 : 2 ≤ finrank ℝ Six := by rw [dim6];decide

abbrev Data (ε A L : ℝ) (f w : ℝ → ℝ) : Prop :=
  0 < ε ∧ π ≤ L ∧ Splice.Returns L f ∧ Splice.Good L ε A f w ∧
    SouthCheck.PositiveCap Six a_pos ε A

theorem witnesses : ∃ ε A L : ℝ, ∃ f w : ℝ → ℝ, Data ε A L f w := by
  obtain ⟨A,c,hA,hc,h⟩ := SouthCheck.threshold (E := Six) a_pos
  obtain ⟨ε,L,f,w,he,hec,_,_,hL,hr,G⟩ := Splice.construct_long hA hc
  exact ⟨ε,A,L,f,w,he,hL,hr,G,(h ε ⟨he,hec⟩).2.2⟩

def PoleTests (b : Base) : Prop :=
  ∀ t : ℝ, ∀ ht : 0 ≤ t, PointTest Six ((b.raiseRadius t ht).tensor 0) TwistNorth.N ∧
    PointTest Six ((b.raiseRadius t ht).tensor 0) (-TwistNorth.N)
def CapTest (b : Base) : Prop :=
  ∀ u ∈ Icc (0:ℝ) 1, ∀ X : Space, ‖X‖ = 1 →
    Compression.height (embed X) ≤ TwistMetric.a → PointTest Six (b.tensor u) X

variable {L ε A : ℝ} {f w : ℝ → ℝ} (G : Splice.Good L ε A f w) (he : 0 < ε)

theorem raising (p : PoleTests (base G he)) (t : ℝ) (ht : 0 ≤ t) :
    Curved Six (((base G he).raiseRadius t ht).tensor 0) := by
  apply curved_of_points
  intro X hX
  rcases eq_or_ne X TwistNorth.N with rfl | h₁
  · exact (p t ht).1
  rcases eq_or_ne X (-TwistNorth.N) with rfl | h₂
  · exact (p t ht).2
  exact raised_interior G he dim6 t ht X hX h₁ h₂

theorem varying (p : PoleTests (base G he)) (c : CapTest (base G he))
    (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : Curved Six ((base G he).tensor u) := by
  apply curved_of_points
  intro X hX
  rcases le_or_gt (Compression.height (embed X)) TwistMetric.a with hc|hc
  · exact c u hu X hX hc
  rcases eq_or_ne X TwistNorth.N with rfl | h₁
  · exact north_connection _ u (p 0 le_rfl).1
  have h₂ : X ≠ -TwistNorth.N := by
    intro hh
    rw [hh,TwistNorth.latitude,inner_neg_left,real_inner_self_eq_norm_sq,TwistNorth.unit,
      one_pow,add_neg_cancel] at hc
    exact (not_lt.mpr a_pos.le) hc
  exact connection_exterior G he dim6 u X hX h₁ h₂ (Or.inr hc)

def Construction : Prop :=
  ∃ g : Tensor Space, Route Six g MetricPath.round ∧ Route Six g (pullback generator g)

theorem assemble (hL : π ≤ L) (hr : Splice.Returns L f)
    (p : PoleTests (base G he)) (c : CapTest (base G he)) : Construction := by
  have hd := direct_curved G he hL hr 0 ⟨le_rfl,zero_le_one⟩
  rw [d0] at hd
  have D := (base G he).removal_route (raising G he p) hd
  exact ⟨(base G he).tensor 0,D.concat (return_to_round G he hL hr),
    (base G he).connection_route (varying G he p c)⟩

theorem family (h : Construction) :
    (∃ d : Angular generator, Positive d Six ∧
       (∀ u, u ≤ 1/4 → d.h u = d.h 0) ∧ (∀ u, 3/4 ≤ u → d.h u = d.h 1)) ∧
    (∀ n : ℕ, Conclusion (power generator n) Six) ∧ Family28 generator Six := by
  obtain ⟨_,D,k⟩ := h
  exact marked_conclusions dim7 dim2 D k

#print axioms witnesses
#print axioms assemble
#print axioms family
end Diameter.Paper
