import Formal.AngularKoszul
import Formal.AngularBounds
import Formal.AngularConclusion

/-!
# From the positive angular path to the smooth metric of prescribed diameter

The only curvature input is positivity evaluated on orthonormal pairs of
each normalized orthographic chart. Every coefficient, frame, compactness
bound and endpoint angular curvature is produced by the preceding proofs.
-/
noncomputable section
open Real Filter Topology Set Module
open scoped RealInnerProductSpace ContDiff
namespace Diameter.AngularProof
open MarkedDouble SliceChart PathConstants
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000

variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {m : Mark E}

def C (g : Angular m) (w : Pair E V) := christoffel (H g w)
def B (g : Angular m) (w : Pair E V) := second (H g w)

def frameC (g : Angular m) : AngularC E V := fun p i => C g (position p,i)
def frameB (g : Angular m) : AngularB E V := fun p i => B g (position p,i)

variable [FiniteDimensional ℝ V]

theorem C_smooth (g : Angular m) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] : SmoothFrames g (C (V := V) g) := by
  intro z hz
  have hy : ‖(coords z).1‖ = 1 := by simp [coords,position]
  have hH := smooth_H g (coords z) hy z.1.1.val
  have hd := smooth_partial (f := H g) hH
  have hi := inverse_at_normal (normal_H g (coords z) z.1.1.val hz.2)
  exact koszul_smooth (H := Function.uncurry (H g)) hH hd hi

theorem B_smooth (g : Angular m) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] : SmoothFrames g (B (V := V) g) := by
  intro z hz
  have hy : ‖(coords z).1‖ = 1 := by simp [coords,position]
  have hH := smooth_H g (coords z) hy z.1.1.val
  have hd := smooth_partial (f := H g) hH
  have hi := inverse_at_normal (normal_H g (coords z) z.1.1.val hz.2)
  exact raisedTime_smooth (H := Function.uncurry (H g)) hH hd hi

theorem frame_regular [Nontrivial V] {g : Angular m} {z : Space E V} (hz : z ∈ Frames g V) :
    Regular (H g (coords z)) (C g (coords z)) (B g (coords z)) (center z) := by
  have hy : ‖(coords z).1‖ = 1 := by simp [coords,position]
  exact regular (smooth_H_fixed g (coords z) hy z.1.1.val)
    (symmetric_H g (coords z) hy hz.1 z.1.1.val) (normal_H g (coords z) z.1.1.val hz.2)

variable [FiniteDimensional ℝ E] [Nontrivial E]

abbrev Verified (g : Angular m) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (b : Schedule) (d : ℝ) := Result g V (frameC g) (frameB g) b d

theorem prescribed (g : Angular m) (hd : finrank ℝ E = finrank ℝ V + 1)
    (hm : 2 ≤ finrank ℝ V) (hp : Positive g V) :
    ∃ t₀ α c : ℝ, 0 < t₀ ∧ 0 < α ∧ 0 < c ∧ c < 1/2 ∧
      ∀ k : ℝ, 1 < k → ∀ δ : ℝ, 0 < δ → ∃ b : Schedule,
        b.start = t₀ ∧ b.rate = α ∧ b.c = c ∧ b.k = k ∧
          b.scale < δ ∧ Verified g V b (π / k) := by
  haveI : Nontrivial V := Module.finrank_pos_iff.mp (by omega : 0 < finrank ℝ V)
  apply prescribed_aux g hd hm (frameC g) (frameB g)
  have hc : ∀ z ∈ Frames g V ×ˢ tests V, 0 < curvature (C g) z :=
    fun z hz => hp _ _ hz.1.1 hz.1.2 _ _ hz.2
  obtain ⟨κ,K,hκ,hK,hb⟩ := uniform_bounds g (C_smooth g V) (B_smooth g V)
    (fun _ hz => frame_regular hz) hc
  exact ⟨κ,K,hκ,hK,fun p i ht => hb (p,i) ht⟩

theorem two_thirds (g : Angular m) (hd : finrank ℝ E = finrank ℝ V + 1)
    (hm : 2 ≤ finrank ℝ V) (hp : Positive g V) :
    ∃ b : Schedule, Verified g V b (2 * π / 3) ∧ π / 2 < 2 * π / 3 := by
  obtain ⟨_,_,_,_,_,_,_,hb⟩ := prescribed g hd hm hp
  obtain ⟨b,_,_,_,_,_,h⟩ := hb (3/2) (by norm_num) 1 (by norm_num)
  rw [show π / (3/2) = 2 * π / 3 by ring] at h
  exact ⟨b,h,by linarith [Real.pi_pos]⟩

theorem almost_maximal (g : Angular m) (hd : finrank ℝ E = finrank ℝ V + 1)
    (hm : 2 ≤ finrank ℝ V) (hp : Positive g V) {η : ℝ} (he : 0 < η) :
    ∃ b : Schedule, Verified g V b b.L ∧ b.scale < η ∧ π/2 < b.L ∧ π-η < b.L ∧ b.L < π := by
  obtain ⟨_,_,_,_,_,_,_,hb⟩ := prescribed g hd hm hp
  obtain ⟨k,h₁,h₂,h₃,h₄⟩ := Sine.choose_k he
  obtain ⟨b,_,_,_,hk,hs,h⟩ := hb k h₁ η he
  refine ⟨b,?_⟩
  rw [Schedule.L,hk]
  exact ⟨h,hs,div_lt_div_of_pos_left pi_pos (zero_lt_one.trans h₁) h₂,h₃,h₄⟩

#print axioms prescribed
#print axioms two_thirds
#print axioms almost_maximal
end Diameter.AngularProof
