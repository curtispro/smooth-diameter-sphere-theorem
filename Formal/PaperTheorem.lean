import Formal.PaperAssembly
import Formal.QuotCheckCap
import Formal.EndCheckRaised
import Formal.AngularPowers

/-!
# Almost maximal diameter on the doubles with explicit quaternionic marking

No curvature, connection, regularity, compactness or path hypotheses are
needed for the construction on the concrete doubles below. The topology
of the marking is identified via the separate theorem of Durán, Püttmann
and Rigas. The final theorem here concerns the metric, not that classification.
-/
noncomputable section
open Real Module Set
open scoped RealInnerProductSpace ContDiff
namespace Diameter.Paper
open TwistMark TwistMetric MarkedDouble MetricPath Stereo QuotCheck AngularProof
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 6000

theorem construction : Construction := by
  obtain ⟨ε,A,L,f,w,he,hL,hr,G,hp⟩ := witnesses
  apply assemble G he hL hr
  · exact fun t ht => ⟨EndCheck.Polar.north_test G he t ht dim6,
      EndCheck.Polar.south_test G he t ht dim6⟩
  · exact fun _ hu X hX hc => connection_cap G he dim6 hp hu X hX hc

/-- A path starting at the unit round metric and ending at its pullback
by the same generator that appears in TwistMark.compression_isotopy. -/
theorem proposition_one :
    ∃ d : Angular generator, Positive d Six ∧
      (∀ u, u ≤ 1/4 → d.h u = d.h 0) ∧ (∀ u, 3/4 ≤ u → d.h u = d.h 1) :=
  (family construction).1

section General
variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ E] [Nontrivial E] [FiniteDimensional ℝ V]
  {m : Mark E}

/-- The prescribed diameter assertion in every dimension m ≥ 2.
AllIndependent uses ordinary inverse-metric Christoffels differentiated
in the preferred chart, for every independent pair of tangent vectors. -/
theorem proposition_two (g : Angular m) (hd : finrank ℝ E = finrank ℝ V + 1)
    (hm : 2 ≤ finrank ℝ V) (hp : Positive g V) :
    ∃ t₀ α c : ℝ, 0 < t₀ ∧ 0 < α ∧ 0 < c ∧ c < 1/2 ∧
      ∀ k : ℝ, 1 < k → ∀ δ : ℝ, 0 < δ → ∃ b : Schedule,
        b.start = t₀ ∧ b.rate = α ∧ b.c = c ∧ b.k = k ∧ b.scale < δ ∧
        Intrinsic g b (π / k) ∧
         (letI := charts b.length_pos m
          letI := manifold b.length_pos m
          AllIndependent (ExplicitDisk.metric g b)) := by
  obtain ⟨t₀,α,c,ht,ha,hc,hc',hb⟩ := prescribed g hd hm hp
  refine ⟨t₀,α,c,ht,ha,hc,hc',?_⟩
  intro k hk δ hδ
  obtain ⟨b,h₁,h₂,h₃,h₄,h₅,H⟩ := hb k hk δ hδ
  exact ⟨b,h₁,h₂,h₃,h₄,h₅,H.distance,all_independent H⟩
end General

theorem all_marked_powers (n : ℕ) : Conclusion (power generator n) Six :=
  (family construction).2.1 n

theorem all_twenty_eight : Family28 generator Six :=
  (family construction).2.2

/-- In particular, the explicit marked double has a smooth metric of
diameter 2π/3 and sectional curvature strictly greater than one. -/
theorem diameter_two_thirds :
    ∃ (g : Angular generator) (b : Schedule),
      π/2 < 2*π/3 ∧ Intrinsic g b (2*π/3) ∧
        (letI := charts b.length_pos generator
         letI := manifold b.length_pos generator
         AllIndependent (ExplicitDisk.metric g b)) := by
  obtain ⟨g,hg,_,_⟩ := proposition_one
  obtain ⟨b,h,hl⟩ := two_thirds g dim7 dim2 hg
  exact ⟨g,b,hl,h.distance,all_independent h⟩

/-- One fixed angular path suffices for all prescribed diameters. -/
theorem prescribed_generator :
    ∃ g : Angular generator, ∀ k : ℝ, 1 < k → ∃ b : Schedule,
      Intrinsic g b (π/k) ∧
        (letI := charts b.length_pos generator
         letI := manifold b.length_pos generator
         AllIndependent (ExplicitDisk.metric g b)) := by
  obtain ⟨g,hg,_,_⟩ := proposition_one
  obtain ⟨_,_,_,_,_,_,_,hb⟩ := proposition_two g dim7 dim2 hg
  refine ⟨g,?_⟩
  intro k hk
  obtain ⟨b,_,_,_,_,_,h⟩ := hb k hk 1 one_pos
  exact ⟨b,h⟩

#print axioms construction
#print axioms proposition_one
#print axioms proposition_two
#print axioms all_marked_powers
#print axioms all_twenty_eight
#print axioms diameter_two_thirds
#print axioms prescribed_generator
end Diameter.Paper
