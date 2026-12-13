import RefereeIdentity
import RefereeInstability

/-! Both counterexample implications use the same single topological premise.
    The alternating sequence is existential, so there is no need for an
    additional hypothesis about the existence of eligible diameters. -/
noncomputable section
open Real Filter Topology Set GromovHausdorff MeasureTheory
open scoped ContDiff ENNReal
namespace Diameter.Paper
open MarkedDouble AngularProof MetricPath TwistMark
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 450000
set_option synthInstance.maxSize 5000
set_option maxRecDepth 7000

theorem both_of_exoticDPR (hX : ExoticDPR) :
    ¬ SmoothDiameterSeven ∧
    ∃ (p : RefPaths) (c T v : ℝ) (b : ℕ → Schedule)
      (h : Common (marks := fun i : Fin 28 => power dpr i.val) p Six b c T),
      0 < c ∧ c < 1/2 ∧ 0 < v ∧
      (∀ n, π/2 < (b n).L ∧ (b n).L < π) ∧
      Tendsto (fun n => (b n).L) atTop (𝓝 π) ∧
      (∀ n, Certified (p (alternating n)) Six (b n) ∧
        Intrinsic (p (alternating n)) (b n) (b n).L ∧
        ENNReal.ofReal v ≤ intrinsicMeasure 7 (Actual (p (alternating n)) (b n)) ∧
        intrinsicMeasure 7 (Actual (p (alternating n)) (b n)) < ⊤) ∧
      Metric.diam (univ : Set h.Limit) = π ∧
      dimH (univ : Set h.Limit) = 7 ∧
      0 < intrinsicMeasure 7 h.Limit ∧ intrinsicMeasure 7 h.Limit < ⊤ ∧
      Tendsto (fun n => toGHSpace (Actual (p (alternating n)) (b n)))
        atTop (𝓝 (toGHSpace h.Limit)) ∧
      ¬ TailDiffeomorphic b := by
  obtain ⟨p,c,T,v,hc,hc',hv,make⟩ := refereed_instability (different_of_exoticDPR hX)
  obtain ⟨D,hd,ld⟩ := referee_example_sequence
  obtain ⟨b,h,he,cert,diam,dim,lo,hi,ord,ns⟩ := make D hd ld
  refine ⟨not_smoothDiameterSeven_of_exoticDPR hX,p,c,T,v,b,h,hc,hc',hv,
    h.diameters.1,h.diameters.2,?_,diam,dim,lo,hi,ord,ns⟩
  intro n
  obtain ⟨g,a,bv,uv⟩ := cert n
  exact ⟨g,by rw [he n]; exact a,bv,uv⟩

#print axioms both_of_exoticDPR
#check both_of_exoticDPR

/-- The same topological input yields instability at each sufficiently
    small radius, for any prescribed sequence of diameters approaching π. -/
theorem instability_small_links_of_exoticDPR (hX : ExoticDPR) :
    ∃ (p : RefPaths) (t α : ℝ), (∀ i, Positive (p i) Six) ∧
      0 < t ∧ 0 < α ∧ 0 < linkBound t α ∧ linkBound t α < 1/4 ∧
      ∀ c : ℝ, 0 < c → c ≤ linkBound t α → ∃ v : ℝ, 0 < v ∧
      ∀ D : ℕ → ℝ, (∀ n, π/2 < D n ∧ D n < π) →
        Tendsto D atTop (𝓝 π) →
        ∃ (b : ℕ → Schedule)
          (h : Common (marks := fun i : Fin 28 => power dpr i.val) p Six b c (CapProfile.finish α t)),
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
  obtain ⟨p,t,α,hp,ht,ha,hl,hu,allLinks⟩ := prescription_small_links
  refine ⟨p,t,α,hp,ht,ha,hl,hu,?_⟩
  intro c hc hcl
  obtain ⟨v,hv,make⟩ := allLinks c hc hcl
  refine ⟨v,hv,?_⟩
  intro D hd lim
  obtain ⟨b,h,he,cert,diam,dim,lo,hi,_,ord⟩ := make D hd lim
  exact ⟨b,h,he,fun n => cert n (alternating n),diam,dim,lo,hi,ord alternating,
    alternation_not_stable (different_of_exoticDPR hX) b⟩

#print axioms instability_small_links_of_exoticDPR
end Diameter.Paper
