import Formal.OriginalMark
import Formal.AngularNoncollapse
import Formal.TwistDimension
import Formal.TwistFinite
import Formal.SuspensionStandard
import Formal.SuspensionUnit

/-! # The original marked doubles and their common noncollapsed limit

All existence assertions for the original map and its powers below are closed.
The classification of these smooth structures uses the separate topological
theorem stated in the paper.
-/
noncomputable section
open Real Module Filter Topology Set GromovHausdorff MeasureTheory
open scoped RealInnerProductSpace ContDiff ENNReal
namespace Diameter.Paper
open MarkedDouble TwistMark AngularProof MetricPath
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 420000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 6000

section General
variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ E] [Nontrivial E]
  {I : Type*} [Nonempty I] {marks : I → Mark E} {paths : ∀ i, Angular (marks i)}

/-- A single choice of schedules, with all metrics certified at every index.
The metric on the limit is the polar length infimum of Section 16. -/
def Convergence (paths : ∀ i, Angular (marks i)) (V : Type)
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] : Prop :=
  ∃ (b : ℕ → Schedule) (c T : ℝ) (h : Common paths V b c T),
    (∀ n, π/2 < (b n).L ∧ (b n).L < π) ∧
    Tendsto (fun n => (b n).L) atTop (𝓝 π) ∧
    Metric.diam (univ : Set h.Limit) = π ∧
    dimH (univ : Set h.Limit) = (finrank ℝ E : ℝ≥0∞) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ i, ghDist (Actual (paths i) (b n)) h.Limit < ε) ∧
    (∀ σ : ℕ → I, Tendsto (fun n => toGHSpace (Actual (paths (σ n)) (b n)))
      atTop (𝓝 (toGHSpace h.Limit))) ∧
    0 < intrinsicMeasure (finrank ℝ E) h.Limit ∧
    intrinsicMeasure (finrank ℝ E) h.Limit < ⊤ ∧
    (∃ v : ℝ, 0 < v ∧ ∀ᶠ n in atTop, ∀ i, ENNReal.ofReal v ≤
      intrinsicMeasure (finrank ℝ E) (Actual (paths i) (b n)))

theorem proposition_two_limit [Finite I] [FiniteDimensional ℝ V]
    (hd : finrank ℝ E = finrank ℝ V + 1) (hm : 2 ≤ finrank ℝ V)
    (hp : ∀ i, Positive (paths i) V) : Convergence paths V := by
  obtain ⟨b,c,T,h⟩ := common_sequence (marks := marks) (paths := paths) hd hm hp
  refine ⟨b,c,T,h,h.diameters.1,h.diameters.2,h.diam,?_,fun _ he => h.uniform_limit he,
    h.limit_for_any_order,h.limit_noncollapse,h.limit_finite,h.noncollapse⟩
  exact Suspension.dim_eq (h.modelHomeo (Suspension.D c) h.uniform h.distinct).toEquiv
    (h.distance_at (Suspension.D c) h.uniform h.distinct) h.positive
end General

theorem original_limit :
    ∃ paths : ∀ i : Fin 28, Angular (power dpr i.val),
      (∀ i, Positive (paths i) Six) ∧
      Convergence (marks := fun i : Fin 28 => power dpr i.val) paths Six := by
  obtain ⟨paths,hp,_⟩ := original_family
  exact ⟨paths,hp,proposition_two_limit (marks := fun i : Fin 28 => power dpr i.val)
    (paths := paths) dim7 dim2 hp⟩

theorem marked_sphere :
    (∀ x : Space, ‖x‖ = 1 → embed (dpr.σ x) = Blakers.attach (embed x)) ∧
    ∃ (g : Angular dpr) (b : Schedule),
      Nonempty (Double Space b.L ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 8)) 1) ∧
      π/2 < 2*π/3 ∧ Intrinsic g b (2*π/3) ∧
        (letI := charts b.length_pos dpr
         letI := manifold b.length_pos dpr
         AllIndependent (ExplicitDisk.metric g b)) := by
  obtain ⟨h,g,b,hl,hg,hc⟩ := original_diameter
  exact ⟨h,g,b,⟨standardSeven b.length_pos⟩,hl,hg,hc⟩

theorem original_powers (n : ℕ) :
    ∃ g : Angular (power dpr n), Positive g Six ∧
      ∀ k : ℝ, 1 < k → ∃ b : Schedule, Intrinsic g b (π/k) ∧
        (letI := charts b.length_pos (power dpr n)
         letI := manifold b.length_pos (power dpr n)
         AllIndependent (ExplicitDisk.metric g b)) := by
  obtain ⟨g,h,_,_⟩ := (original_route.powers n).close
  have hg := MetricPath.positive g h
  obtain ⟨_,_,_,_,_,_,_,hb⟩ := proposition_two g dim7 dim2 hg
  refine ⟨g,hg,?_⟩
  intro k hk
  obtain ⟨b,_,_,_,_,_,hv⟩ := hb k hk 1 one_pos
  exact ⟨b,hv⟩

#print axioms proposition_two_limit
#print axioms original_limit
#print axioms marked_sphere
#print axioms original_powers
end Diameter.Paper
