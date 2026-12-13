import Formal.AngularWidth
import Formal.AngularHausdorff
import Formal.TwistAnnulus
import Formal.CommonSuspension

/-!
# Noncollapse in intrinsic Hausdorff measure

The map from the closed middle band to Euclidean space reads the angle
as radius and the final marking as direction. Its image contains a fixed
open annulus. The Lipschitz bound is independent of the index and the
marking. Thus the Hausdorff measure of the actual spaces is uniformly
positive in their full dimension. The same holds on the common limit.
-/
noncomputable section
open Real Filter Topology Set Module MeasureTheory
open scoped RealInnerProductSpace NNReal ENNReal MeasureTheory
namespace Diameter.AngularProof
open MarkedDouble BandLimit
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ E] [Nontrivial E] {m : Mark E}
  {I : Type*} {marks : I → Mark E} {paths : ∀ i, Angular (marks i)}
  {b : ℕ → Schedule} {c T : ℝ}

def annulusLip (hc : 0 < c) : ℝ≥0 :=
  ⟨annulusConst c * 4, mul_nonneg (annulusConst_pos hc).le (by norm_num)⟩

theorem annulusLip_pos (hc : 0 < c) : 0 < annulusLip hc :=
  show (0:ℝ) < annulusConst c * 4 from mul_pos (annulusConst_pos hc) (by norm_num)

theorem actual_lip (g : Angular m) (s : Schedule) (hc : 0 < c) (he : s.c = c)
    (hk : 1 < s.k) (hf : Fits s.c s.k s.scale s.T (π/16) 1) :
    LipschitzOnWith (annulusLip hc) (AngularProof.read (correspondence g s))
      (zone (correspondence g s) (π/4)) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  have h := Suspension.middle_actual g s hk hf hx hy
  rw [he] at h
  apply (read_dist _ hc hx hy).trans
  change _ ≤ annulusConst c * 4 * dist x y
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h (annulusConst_pos hc).le

namespace Common

variable (h : Common paths V b c T)

include h in
theorem noncollapse :
    ∃ v : ℝ, 0 < v ∧ ∀ᶠ n in atTop, ∀ i, ENNReal.ofReal v ≤
      intrinsicMeasure (finrank ℝ E) (Actual (paths i) (b n)) := by
  have hg : 0 < π/4 := by positivity
  have hs : π/4 < π/2 := by linarith [pi_pos]
  obtain ⟨v,hv,hv'⟩ := uniform_image_floor (annulus_nonempty (E := E) hg hs)
    (annulusLip_pos h.positive)
  refine ⟨v,hv,?_⟩
  filter_upwards [h.fits (show 0 < π/16 by positivity) (by linarith [pi_pos]) zero_lt_one]
    with n hn i
  rw [← h.fixed_c n,← h.fixed_T n] at hn
  exact hv' _ _ _ (actual_lip (paths i) (b n) h.positive (h.fixed_c n) (h.k_gt n) hn)
    (reads _ hg hs)

variable [Nonempty I]

theorem limit_noncollapse :
    0 < intrinsicMeasure (finrank ℝ E) h.Limit := by
  let j : h.Limit ≃ Double E π := Equiv.refl _
  let K : ℝ≥0 := ⟨annulusConst c,(annulusConst_pos h.positive).le⟩
  have hk : 0 < K := show (0:ℝ) < annulusConst c from annulusConst_pos h.positive
  have hl : LipschitzOnWith K (AngularProof.read j) (zone j (π/4)) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    exact read_dist j h.positive hx hy
  have hg : 0 < π/4 := by positivity
  have hs : π/4 < π/2 := by linarith [pi_pos]
  exact (imageFloor_pos (annulus_nonempty (E := E) hg hs) K).trans_le
    (imageFloor_le hk hl (reads j hg hs))

#print axioms noncollapse
#print axioms limit_noncollapse
end Common
end Diameter.AngularProof
