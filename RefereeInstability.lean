import RefereeAssembly
import RefereeAlternation

/-!
# A single conditional instability theorem, including the actual metrics

The only hypothesis about topology is DifferentDoubles. The lower measure
bound is for Hausdorff measure, and the limit metric is the polar length
infimum. This file makes no classification or Alexandrov closure assumption.
-/
noncomputable section
open Real Filter Topology Set GromovHausdorff MeasureTheory Module
open scoped RealInnerProductSpace ContDiff ENNReal
namespace Diameter.Paper
open MarkedDouble AngularProof MetricPath TwistMark BandLimit
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 450000
set_option synthInstance.maxSize 5000
set_option maxRecDepth 7000

theorem refereed_instability (top : DifferentDoubles) :
    ∃ (p : RefPaths) (c T v : ℝ), 0 < c ∧ c < 1/2 ∧ 0 < v ∧
      ∀ D : ℕ → ℝ, (∀ n, π/2 < D n ∧ D n < π) →
        Tendsto D atTop (𝓝 π) →
        ∃ (b : ℕ → Schedule)
          (h : Common (marks := fun i : Fin 28 => power dpr i.val) p Six b c T),
          (∀ n, (b n).L = D n) ∧
          (∀ n, Certified (p (alternating n)) Six (b n) ∧
            Intrinsic (p (alternating n)) (b n) (D n) ∧
            ENNReal.ofReal v ≤ intrinsicMeasure 7 (Actual (p (alternating n)) (b n)) ∧
            intrinsicMeasure 7 (Actual (p (alternating n)) (b n)) < ⊤) ∧
          Metric.diam (univ : Set h.Limit) = π ∧
          dimH (univ : Set h.Limit) = 7 ∧
          0 < intrinsicMeasure 7 h.Limit ∧ intrinsicMeasure 7 h.Limit < ⊤ ∧
          Tendsto (fun n => toGHSpace (Actual (p (alternating n)) (b n)))
             atTop (𝓝 (toGHSpace h.Limit)) ∧
          ¬ TailDiffeomorphic b := by
  obtain ⟨p,c,T,v,hc,hc',hv,_,make⟩ := refereed_prescription
  refine ⟨p,c,T,v,hc,hc',hv,?_⟩
  intro D hd lim
  obtain ⟨b,h,he,cert,diam,dim,lo,hi,_,ord⟩ := make D hd lim
  exact ⟨b,h,he,fun n => cert n (alternating n),diam,dim,lo,hi,ord alternating,
    alternation_not_stable top b⟩

/-- Exhibit an eligible diameter sequence to rule out an empty domain. -/
theorem referee_example_sequence :
    ∃ D : ℕ → ℝ, (∀ n, π/2 < D n ∧ D n < π) ∧ Tendsto D atTop (𝓝 π) := by
  obtain ⟨p,hp,_⟩ := original_family
  obtain ⟨b,_,_,h⟩ :=
    common_sequence (marks := fun i : Fin 28 => power dpr i.val) (paths := p) dim7 dim2 hp
  exact ⟨fun n => (b n).L,h.diameters⟩

#print axioms refereed_instability
#print axioms referee_example_sequence
end Diameter.Paper
