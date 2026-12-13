import Formal.SuspensionAttaching
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Instances.Sphere

/-! Reduction to the precise external smooth-topology statement.

The target has Mathlib's stereographic sphere atlas. The input to the
conditional theorem is exoticity of just the fixed unit-ball double from
the quaternionic formula in original_at_seam and original_on_collar. -/
noncomputable section
open Real Set
open scoped Manifold ContDiff
namespace Diameter.MarkedDouble
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def rescaleDiffeomorph {D L : ℝ} (hD : 0 < D) (hL : 0 < L) (m : Mark E) :
    letI := charts hD m
    letI := charts hL m
    Double E D ≃ₘ⟮𝓘(ℝ,E),𝓘(ℝ,E)⟯ Double E L := by
  letI := charts hD m
  letI := charts hL m
  exact ⟨(rescale hD hL).toEquiv,stretch_smooth hD hL m,stretch_smooth hL hD m⟩

#print axioms rescaleDiffeomorph
end Diameter.MarkedDouble

namespace Diameter.Paper
open TwistMark MarkedDouble AngularProof

def ExoticDPR : Prop :=
  letI := charts (show (0:ℝ) < 2 by norm_num) dpr
  IsEmpty (Double Space 2 ≃ₘ⟮𝓘(ℝ,Space),𝓡 7⟯ S7)

theorem exotic_rescaling (h : ExoticDPR) {D : ℝ} (hD : 0 < D) :
    letI := charts hD dpr
    IsEmpty (Double Space D ≃ₘ⟮𝓘(ℝ,Space),𝓡 7⟯ S7) := by
  have h₂ : (0:ℝ) < 2 := by norm_num
  letI := charts h₂ dpr
  letI := charts hD dpr
  change IsEmpty (Double Space 2 ≃ₘ⟮𝓘(ℝ,Space),𝓡 7⟯ S7) at h
  exact ⟨fun f => h.false ((rescaleDiffeomorph h₂ hD dpr).trans f)⟩

/-- The non-diffeomorphism premise is explicit. Geometry and the
topological homeomorphism use no exoticity hypothesis. -/
theorem counterexample_of_exoticDPR (h : ExoticDPR) :
    ∃ (g : Angular dpr) (b : Schedule),
      π/2 < 2*π/3 ∧ Intrinsic g b (2*π/3) ∧
      CompactSpace (Double Space b.L) ∧ Nonempty (Double Space b.L ≃ₜ S7) ∧
      (letI := charts b.length_pos dpr
       letI := manifold b.length_pos dpr
       AllIndependent (ExplicitDisk.metric g b) ∧
       IsEmpty (Double Space b.L ≃ₘ⟮𝓘(ℝ,Space),𝓡 7⟯ S7)) := by
  obtain ⟨g,b,hd,hg,eh,hs,_⟩ := geometric_witness
  exact ⟨g,b,hd,hg,compact _,eh,hs,exotic_rescaling h b.length_pos⟩

#print axioms exotic_rescaling
#print axioms counterexample_of_exoticDPR
end Diameter.Paper
