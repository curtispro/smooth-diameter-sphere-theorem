import Formal.PaperPowers
import Formal.AngularFamily

/-!
# A common prescription on the marked doubles for the first 28 powers

The dimension is generic. 28 indexes the applications in the paper.
The topology of the marking is a separate matter.
-/
noncomputable section
open Real Module Set
open scoped RealInnerProductSpace ContDiff
namespace Diameter.MetricPath
open MarkedDouble AngularProof
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 4096
variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {g : Tensor E} {m : Mark E}
  [FiniteDimensional ℝ E] [Nontrivial E] [FiniteDimensional ℝ V]

def Family28 (m : Mark E) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] : Prop :=
  ∃ paths : ∀ i : Fin 28, Angular (power m i.val),
    (∀ i, Positive (paths i) V) ∧
    ∃ t₀ α c : ℝ, 0 < t₀ ∧ 0 < α ∧ 0 < c ∧ c < 1/2 ∧
      ∀ k : ℝ, 1 < k → ∀ δ : ℝ, 0 < δ → ∃ b : Schedule,
        b.start = t₀ ∧ b.rate = α ∧ b.c = c ∧ b.k = k ∧ b.scale < δ ∧
          ∀ i, Certified (paths i) V b ∧ Intrinsic (paths i) b (π/k)

theorem family28 (hd : finrank ℝ E = finrank ℝ V + 1) (hm : 2 ≤ finrank ℝ V)
    (r : Route V (round : Tensor E) (pullback m round)) :
    Family28 m V := by
  haveI : Nontrivial V := finrank_pos_iff.mp (by omega : 0 < finrank ℝ V)
  have h (i : Fin 28) : ∃ d : Angular (power m i.val), Positive d V := by
    obtain ⟨d,h,_,_⟩ := (r.powers i.val).close
    exact ⟨d,positive d h⟩
  choose paths hp using h
  obtain ⟨t₀,α,c,ht,ha,hc,hc',hb⟩ :=
    simultaneous (marks := fun i : Fin 28 => power m i.val) (paths := paths) hd hm hp
  refine ⟨paths,hp,t₀,α,c,ht,ha,hc,hc',?_⟩
  intro k hk δ hδ
  obtain ⟨b,h₁,h₂,h₃,h₄,h₅,H⟩ := hb k hk δ hδ
  exact ⟨b,h₁,h₂,h₃,h₄,h₅,fun i => ⟨H i, by rw [← h₄];exact (H i).1.distance⟩⟩

theorem marked_conclusions (hd : finrank ℝ E = finrank ℝ V + 1) (hm : 2 ≤ finrank ℝ V)
    (D : Route V g round) (k : Route V g (pullback m g)) :
    (∃ d : Angular m, Positive d V ∧
       (∀ u, u ≤ 1/4 → d.h u = d.h 0) ∧ (∀ u, 3/4 ≤ u → d.h u = d.h 1)) ∧
    (∀ n : ℕ, Conclusion (power m n) V) ∧ Family28 m V := by
  haveI : Nontrivial V := finrank_pos_iff.mp (by omega : 0 < finrank ℝ V)
  obtain ⟨d,h,hl,hr⟩ := marked D k
  exact ⟨⟨d,positive d h,hl,hr⟩,all_powers hd hm D k,
    family28 hd hm ((D.reverse.concat k).concat (D.pull m))⟩

#print axioms family28
#print axioms marked_conclusions
end Diameter.MetricPath
