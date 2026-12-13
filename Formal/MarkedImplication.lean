import Formal.AngularMain
import Formal.MetricRoute

/-!
# The two geometric implications on the same parametrized sphere

All hypotheses on the deformations refer to the angular sphere itself.
The conclusion uses the explicit global smooth metric on its marked
double, with all its coordinate plane inequalities and actual diameter.
-/
open Set Filter Topology Real Module
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace Diameter.MetricPath
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 4096
open MarkedDouble PathConstants AngularProof

variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {g h : Tensor E} {m : Mark E}

theorem atPoint [Nontrivial V] (d : Angular m) (t : ℝ) (w : Pair E V)
    (hy : ‖w.1‖ = 1) (hi : ∀ X, ⟪w.1,w.2 X⟫ = 0)
    (hn : ∀ X Y, d.h t w.1 (w.2 X) (w.2 Y) = ⟪X,Y⟫) (h : Curved V (d.h t)) :
    ∀ X Y : V, Orthonormal ℝ ![X,Y] →
      0 < ⟪SliceChart.sliceCurvature (C d w) (t,0) X Y Y,X⟫ := by
  have hφ : parametrized (CoveredPath.sphere w.1 w.2) :=
    ⟨CoveredPath.sphere_smooth _ _,CoveredPath.sphere_unit hy w.2 hi⟩
  have he : ∀ᶠ v in 𝓝 (0:V), H d w (t,v) = coord (d.h t) (CoveredPath.sphere w.1 w.2) v :=
    Eventually.of_forall fun _ => rfl
  apply h _ hφ t (H d w) he (normal_H d w t hn) (C d w) (B d w)
  exact regular (smooth_H_fixed d w hy t) (symmetric_H d w hy hi t) (normal_H d w t hn)

theorem positive [Nontrivial V] (d : Angular m) (h : ∀ u : ℝ, Curved V (d.h u)) :
    Positive d V := by
  intro p i hi hn
  have hy : ‖position p‖ = 1 := by simp [position]
  exact atPoint d p.1.val (position p,i) hy hi hn (h p.1.val)

variable [FiniteDimensional ℝ E] [Nontrivial E]

theorem combine (hd : finrank ℝ E = finrank ℝ V + 1) (hm : 2 ≤ finrank ℝ V)
    (D : Route V g round) (k : Route V g (pullback m g)) :
    ∃ d : Angular m, Positive d V ∧
      (∀ u, u ≤ 1/4 → d.h u = d.h 0) ∧ (∀ u, 3/4 ≤ u → d.h u = d.h 1) ∧
      ∃ t₀ α c : ℝ, 0 < t₀ ∧ 0 < α ∧ 0 < c ∧ c < 1/2 ∧
      ∀ K : ℝ, 1 < K → ∀ δ : ℝ, 0 < δ → ∃ b : Schedule,
        b.start = t₀ ∧ b.rate = α ∧ b.c = c ∧ b.k = K ∧
          b.scale < δ ∧ Verified d V b (π/K) := by
  haveI : Nontrivial V := finrank_pos_iff.mp (by omega : 0 < finrank ℝ V)
  obtain ⟨d,h,hl,hr⟩ := marked D k
  have hp := positive d h
  exact ⟨d,hp,hl,hr,prescribed d hd hm hp⟩

theorem route_to_diameter (hd : finrank ℝ E = finrank ℝ V + 1) (hm : 2 ≤ finrank ℝ V)
    (g : Route V (round : Tensor E) (pullback m round)) :
    ∃ d : Angular m, Positive d V ∧
      ∀ η : ℝ, 0 < η → ∃ b : Schedule, Verified d V b b.L ∧ b.scale < η ∧
        π / 2 < b.L ∧ π - η < b.L ∧ b.L < π := by
  haveI : Nontrivial V := finrank_pos_iff.mp (by omega : 0 < finrank ℝ V)
  obtain ⟨d,h,_,_⟩ := g.close
  have hp := positive d h
  exact ⟨d,hp,fun _ he => almost_maximal d hd hm hp he⟩

#print axioms positive
#print axioms combine
#print axioms route_to_diameter
end Diameter.MetricPath
