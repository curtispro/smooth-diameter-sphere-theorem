import Formal.SuspensionExotic

/-! The implication in the proposed smooth diameter theorem, specialized
to a fixed seven-dimensional model space. A proof of even this restricted
implication would identify the fixed DPR double smoothly with the standard
sphere. The converse obstruction uses the external exoticity statement. -/
noncomputable section
open Real Set Bundle Manifold
open scoped ContDiff
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 6000

namespace Diameter.MarkedDouble

theorem connected {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Nontrivial E] {D : ℝ} (hD : 0 < D) (m : Mark E) :
    ConnectedSpace (Double E D) := by
  let P := polar E hD
  letI := charts hD m
  apply connectedSpace_iff_connectedComponent.mpr
  refine ⟨P.N,eq_univ_of_univ_subset ?_⟩
  intro p _
  have hc : ContinuousOn (P.ray p) (Icc 0 D) :=
    (IntrinsicDiameter.ray_smooth hD m p).continuousOn
  have h := isPreconnected_Icc.image (P.ray p) hc
  exact h.subset_connectedComponent
    (show P.N ∈ P.ray p '' Icc 0 D from ⟨0,⟨le_rfl,hD.le⟩,P.north p⟩)
    ⟨P.ρ p,P.bounds p,P.through p⟩
end Diameter.MarkedDouble

namespace Diameter.Paper
open MarkedDouble AngularProof TwistMark

/-- Restrict the claim to compact, complete, connected smooth manifolds
that already admit a homeomorphism to the topological seven-sphere. -/
def SmoothDiameterSeven : Prop :=
  ∀ (M : Type) [MetricSpace M] [CompleteSpace M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace Space M] [IsManifold 𝓘(ℝ,Space) ∞ M]
    (A : ContMDiffRiemannianMetric 𝓘(ℝ,Space) ∞ Space
      (fun x : M => TangentSpace 𝓘(ℝ,Space) x)),
    (letI : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ,Space) x) :=
       ⟨A.toRiemannianMetric⟩
     IsRiemannianManifold 𝓘(ℝ,Space) M) →
    Nonempty (M ≃ₜ S7) → π/2 < Metric.diam (univ : Set M) →
    AllIndependent A → Nonempty (M ≃ₘ⟮𝓘(ℝ,Space),𝓡 7⟯ S7)

/-- Unconditional implication with a specific diffeomorphism type
in its conclusion. -/
theorem standard_of_smoothDiameterSeven (H : SmoothDiameterSeven) :
    letI := charts (show (0:ℝ) < 2 by norm_num) dpr
    Nonempty (Double Space 2 ≃ₘ⟮𝓘(ℝ,Space),𝓡 7⟯ S7) := by
  obtain ⟨g,b,hd,hg,eh,hs,_⟩ := geometric_witness
  have h₂ : (0:ℝ) < 2 := by norm_num
  letI := charts h₂ dpr
  letI := ExplicitDisk.geometry g b
  letI := charts b.length_pos dpr
  letI := manifold b.length_pos dpr
  letI := MarkedDouble.compact (E:=Space) b.L
  letI := MarkedDouble.connected b.length_pos dpr
  have ht : Metric.diam (univ : Set (Double Space b.L)) = 2*π/3 := hg
  obtain ⟨f⟩ := H (Double Space b.L) (ExplicitDisk.metric g b)
    (ExplicitDisk.intrinsic g b) eh (hd.trans_eq ht.symm) hs
  exact ⟨(rescaleDiffeomorph h₂ b.length_pos dpr).trans f⟩

theorem not_smoothDiameterSeven_of_exoticDPR (h : ExoticDPR) : ¬ SmoothDiameterSeven := by
  intro H
  obtain ⟨f⟩ := standard_of_smoothDiameterSeven H
  letI := charts (show (0:ℝ) < 2 by norm_num) dpr
  change IsEmpty (Double Space 2 ≃ₘ⟮𝓘(ℝ,Space),𝓡 7⟯ S7) at h
  exact h.false f

#print axioms MarkedDouble.connected
#print axioms standard_of_smoothDiameterSeven
#print axioms not_smoothDiameterSeven_of_exoticDPR
end Diameter.Paper
