import Formal.SuspensionStandard
import Formal.SuspensionUnit
import Formal.OriginalMark

/-! The uncompressed quaternionic attachment on the two closed unit
balls, the radial reversal on the overlap, and its smooth rescaling to
the actual length parameter of the curved manifold. -/
noncomputable section
open Set Real
open scoped ContDiff Manifold
namespace Diameter.Paper
open TwistMark MarkedDouble AngularProof

theorem original_at_seam (X Y : HalfBall Space 2) :
    unitSeam dpr (.inl X) = unitSeam dpr (.inr Y) ↔
      ‖X.val‖ = 1 ∧ embed Y.val = Blakers.attach (embed X.val) := by
  rw [unit_identification]
  apply and_congr_right
  intro h
  rw [← original_formula X.val h,embedding.eq_iff]

theorem original_on_collar {x : Space} (hx : ‖x‖ = 1) {s : ℝ} (hs : s ∈ Ioo (-1:ℝ) 1) :
    let h₂ : (0:ℝ) < 2 := by norm_num
    embed (south h₂ dpr ((north Space h₂).symm ((1+s) • x))) =
      (1-s) • Blakers.attach (embed x) := by
  intro h₂
  rw [(seam_collar dpr hx hs).2.2.1,map_smul,original_formula x hx]

abbrev S7 := ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (7+1))) 1)

/-- A single explicit geometric witness, with a homeomorphism to the
sphere and a smooth identification with the fixed two-disk model. -/
theorem geometric_witness :
    ∃ (g : Angular dpr) (b : Schedule),
      π/2 < 2*π/3 ∧ Intrinsic g b (2*π/3) ∧
      Nonempty (Double Space b.L ≃ₜ S7) ∧
      (letI := charts b.length_pos dpr
       letI := manifold b.length_pos dpr
       AllIndependent (ExplicitDisk.metric g b)) ∧
      (letI := charts b.length_pos dpr
       letI := charts (show (0:ℝ) < 2 by norm_num) dpr
       ∃ e : Double Space b.L ≃ₜ Double Space 2, ContMDiff 𝓘(ℝ,Space) 𝓘(ℝ,Space) ∞ e ∧
         ContMDiff 𝓘(ℝ,Space) 𝓘(ℝ,Space) ∞ e.symm) := by
  obtain ⟨g,b,hd,hg,hs⟩ := original_diameter.2
  exact ⟨g,b,hd,hg,⟨standardSeven b.length_pos⟩,hs,normalized_model b.length_pos dpr⟩

#print axioms original_at_seam
#print axioms original_on_collar
#print axioms geometric_witness
end Diameter.Paper
