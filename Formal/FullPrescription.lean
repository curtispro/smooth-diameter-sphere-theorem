import Formal.CompletePaper
import Formal.AngularFinite

/-! # A single choice for the entire interval of prescribed diameters

Choose first, then allow any sequence of parameters approaching one
within (1,2), including nonmonotone sequences, and arbitrary orders of the
markings. The restriction k < 2 applies only to the tail used for limits.
-/
noncomputable section
open Real Module Filter Topology Set GromovHausdorff MeasureTheory
open scoped RealInnerProductSpace ContDiff ENNReal
namespace Diameter.Paper
open MarkedDouble TwistMark AngularProof MetricPath
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 6000

section General
variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ E] [Nontrivial E]
  {I : Type*} {marks : I → Mark E} {paths : ∀ i, Angular (marks i)}

abbrev Parameter := {k : ℝ // 1 < k}

def Prescription (paths : ∀ i, Angular (marks i)) (V : Type)
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] : Prop :=
  ∃ (s : Parameter → Schedule) (c T : ℝ), 0 < c ∧ c < 1/2 ∧
    (∀ k, (s k).k = k.val ∧ (s k).c = c ∧ (s k).scale < k.val - 1 ∧
      ∀ i, Certified (paths i) V (s k) ∧ Intrinsic (paths i) (s k) (π / k.val) ∧
        intrinsicMeasure (finrank ℝ E) (Actual (paths i) (s k)) < ⊤) ∧
    ∀ a : ℕ → Parameter, (∀ n, (a n).val < 2) →
      Tendsto (fun n => (a n).val) atTop (𝓝 1) → Common paths V (s ∘ a) c T

theorem full_prescription [Finite I] [FiniteDimensional ℝ V]
    (hd : finrank ℝ E = finrank ℝ V + 1) (hm : 2 ≤ finrank ℝ V)
    (hp : ∀ i, Positive (paths i) V) : Prescription paths V := by
  obtain ⟨t,α,c,ht,ha,hc,hc',hb⟩ :=
    simultaneous (marks := marks) (paths := paths) hd hm hp
  choose s h₁ h₂ h₃ h₄ h₅ hv using fun k : Parameter =>
    hb k.val k.property (k.val - 1) (sub_pos.mpr k.property)
  refine ⟨s,c,CapProfile.finish α t,hc,hc',?_,?_⟩
  · intro k
    refine ⟨h₄ k,h₃ k,h₅ k,fun i => ⟨hv k i,?_,actual_finite _ _⟩⟩
    rw [← h₄ k]
    exact (hv k i).1.distance
  · intro a h2 hv'
    refine ⟨hc,hc',ht.trans (CapProfile.finish_gt_start ha ht),fun n => h₃ (a n),
      ?_,?_,?_,?_,?_,fun n i => hv (a n) i⟩
    · intro n
      simp only [Function.comp_apply, Schedule.T,h₁,h₂]
    · intro n
      simp only [Function.comp_apply,h₄]
      exact (a n).property
    · intro n
      simpa only [Function.comp_apply,h₄] using h2 n
    · simpa only [Function.comp_apply,h₄] using hv'
    · have h0 : Tendsto (fun n => (a n).val - 1) atTop (𝓝 0) := by
        simpa using hv'.sub_const 1
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
        (fun n => (s (a n)).ha.le) (fun n => (h₅ (a n)).le)
end General

theorem original_prescription :
    ∃ paths : ∀ i : Fin 28, Angular (power dpr i.val),
      (∀ i, Positive (paths i) Six) ∧
      Prescription (marks := fun i : Fin 28 => power dpr i.val) paths Six := by
  obtain ⟨paths,hp,_⟩ := original_family
  exact ⟨paths,hp,full_prescription (marks := fun i : Fin 28 => power dpr i.val)
    (paths := paths) dim7 dim2 hp⟩

#print axioms full_prescription
#print axioms original_prescription
end Diameter.Paper
