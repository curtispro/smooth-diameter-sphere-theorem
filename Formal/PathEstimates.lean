import Formal.CapKoszul
import Formal.DoubleWarp

/-!
# Common witnesses for the two local geometry arguments

This is an applied estimate, not the assertion that the quotient is a
Riemannian metric on the given manifold. In particular the InChart and
BasicLifts data in ProductStages must be constructed for that metric.
-/
noncomputable section
open Real Filter Topology
open scoped ContDiff RealInnerProductSpace
namespace Diameter.PathEstimates
open North SouthProfile FourFrame

/-- The full cap estimate starts with first bracket derivatives in a
normal frame and the geometric identities listed in CapKoszul.Primitives and CapKoszul.Germs. -/
def CapEstimate (ε A B K : ℝ) : Prop :=
  ∀ {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [NormedAddCommGroup V] [InnerProductSpace ℝ V],
    ∀ (p : EntryBounds.Data E V) (J : Curv (E × V)) (g : CapKoszul.Frame E V),
      EntryBounds.Bounds p B K → CapKoszul.Primitives p ε A g → CapKoszul.Germs J g → Symm J →
    ∀ (x y : E) (u v : V), ‖x‖^2+‖u‖^2 = 1 → ‖y‖^2+‖v‖^2 = 1 →
      ⟪x,y⟫ + ⟪u,v⟫ = 0 → 0 < sectionQ J (x,u) (y,v)

/-- Exact agreement near the entire closed support, with a strict margin.
The right alternative is the open exterior. The radius variable is the
inward distance from the southern pole. -/
def Cover (L ε A : ℝ) (f w : ℝ → ℝ) : Prop :=
  ∀ ρ ∈ Set.Icc 0 L,
    ((ρ < R ∧ ∀ᶠ s in 𝓝[Set.Icc 0 L] (L-ρ), f s = F L s ∧ w s = r ε A L s)
      ∨ R/2 < ρ)

theorem cover {L ε A : ℝ} {f w : ℝ → ℝ} (g : Splice.Good L ε A f w) :
    Cover L ε A f w := by
  obtain ⟨h, _, hh, hs⟩ := g.south
  intro ρ hρ
  rcases le_or_gt ρ (R/2) with h₀ | h₀
  · left
    refine ⟨by linarith [R_pos], ?_⟩
    have h₁ : L-R+h < L-ρ := by linarith
    filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds h₁),
      self_mem_nhdsWithin] with s hx hx'
    exact hs s ⟨le_of_lt hx, hx'.2⟩
  · exact Or.inr h₀

/-- The southern all-planes bound, the regular product stages, both poles
of the base interpolation, and the final marking use the same L, ε, f, w. -/
theorem common (B K : ℝ) :
    ∃ A ε L : ℝ, ∃ f w : ℝ → ℝ, 0 < A ∧ 0 < ε ∧ ε < 1/4 ∧ ε*A < 1/4 ∧
      Splice.Good L ε A f w ∧ Cover L ε A f w ∧
      CapEstimate ε A B K ∧ DoubleWarp.ProductStages L f w ∧
      ∀ t ∈ Set.Icc (0:ℝ) 1,
        let v := Return.path t f (Return.roundProfile L)
        Return.Pole v ∧ Return.Pole (fun x => v (L-x)) ∧
        (∀ s ∈ Set.Ioo 0 L, Return.Interior v s) ∧
        Set.BijOn (Marking.angle L t) (Set.Icc 0 L) (Set.Icc 0 π) ∧
        (∀ s : ℝ, 0 < deriv (Marking.angle L t) s) := by
  obtain ⟨A, ε, L, f, w, hA, he, he1, heA, g, hs⟩ := Splice.combined B K
  refine ⟨A, ε, L, f, w, hA, he, he1, heA, g, cover g, ?_, DoubleWarp.global_stages g, ?_⟩
  · intro E V _ _ _ _ p J frame bounds prim germs sym
    exact hs p J bounds (CapKoszul.components (CapKoszul.of_germs prim germs)) sym
  · intro t ht
    obtain ⟨hn, hs', hi⟩ := g.deform.2 t ht
    exact ⟨hn, hs', hi, Marking.angle_interval g.room ht, Marking.angle_deriv_pos g.room ht⟩

open EntryBounds CapKoszul

/-- Equivalent use of compact parameter spaces. No operator bounds,
choice of amplitude, or upper threshold for the scale need to be supplied. -/
theorem compact_common {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {X : Type*} [TopologicalSpace X] {S : Set X}
    {curvatureFamily : X → E →L[ℝ] E →L[ℝ] V} {dcurvatureFamily : X → E →L[ℝ] E →L[ℝ] E →L[ℝ] V}
    (hS : IsCompact S) (hcurvatureFamily : ContinuousOn curvatureFamily S) (hdcurvatureFamily : ContinuousOn dcurvatureFamily S) :
    ∃ A e L : ℝ, ∃ F w : ℝ → ℝ, 0 < A ∧ 0 < e ∧ e < 1/4 ∧ e*A < 1/4 ∧
      Splice.Good L e A F w ∧ Cover L e A F w ∧ DoubleWarp.ProductStages L F w ∧
      ∀ t ∈ S, ∀ (p : Data E V) (f : Frame E V) (R : Curv (E × V)),
        1/2 ≤ p.height → p.height ≤ 1 → ‖p.grad‖ ≤ 1 →
        (∀ x y, p.ω x y = curvatureFamily t x y) → (∀ x y z, p.dω x y z = dcurvatureFamily t x y z) →
        Primitives p e A f → Germs R f → Symm R →
        ∀ (x y : E) (u v : V), ‖x‖^2+‖u‖^2 = 1 → ‖y‖^2+‖v‖^2 = 1 →
          ⟪x,y⟫ + ⟪u,v⟫ = 0 → 0 < sectionQ R (x,u) (y,v) := by
  obtain ⟨A, hA, ha⟩ := CapKoszul.compact_uniform hS hcurvatureFamily hdcurvatureFamily
  obtain ⟨c, hc, h⟩ := (nhdsGT_basis (0:ℝ)).eventually_iff.mp ha
  obtain ⟨e, L, F, w, he, hec, he1, heA, g, hp⟩ := DoubleWarp.choose_global hA hc
  exact ⟨A, e, L, F, w, hA, he, he1, heA, g, cover g, hp, (h ⟨he, hec⟩).2.2.2⟩

#print axioms compact_common
#print axioms common
#print axioms Splice.construct
#print axioms Splice.Good.deform
#print axioms Splice.combined
#print axioms CapKoszul.components
end Diameter.PathEstimates
