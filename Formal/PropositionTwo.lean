import Formal.CoveredPath
import Formal.ExplicitDisk

/-!
# The path-to-double implication with explicit local curvature

The hypotheses describe the marked angular path and its differential
data in sphere charts. The conclusion uses the Cartesian tensors N and S that
define ExplicitDisk.metric. It records their pullback formulas and pole
germs, the coordinate sectional curvature test including coverage, and
the intrinsic diameter in that metric. See the accompanying proof for
construction of Covered from ordinary smooth angular data and the
coordinate interpretation of curvature.
-/

open Set Filter Topology Real Bundle Manifold
open scoped ContDiff RealInnerProductSpace
noncomputable section
namespace Diameter.PropositionTwo
open MarkedDouble IntrinsicDiameter CoveredPath ExplicitDisk
variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Nontrivial V]
  {m : Mark E} {g : Angular m} {A : PathToDouble.Family g}

def Intrinsic (g : Angular m) (b : Schedule) (d : ℝ) : Prop :=
  letI := ExplicitDisk.geometry g b
  Metric.diam (Set.univ : Set (Double E b.L)) = d

structure Result (A : PathToDouble.Family g) (V : Type) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (b : Schedule) (d : ℝ) : Prop where
  north : g.NorthFormula b (N g b)
  south : g.SouthFormula b (S g b)
  centers : (N g b =ᶠ[𝓝 0] PolePullback.form b) ∧ (S g b =ᶠ[𝓝 0] PolePullback.form b)
  polar_tensor (p : Double E b.L) (hp : level p ∈ Ioo 0 b.L) :
    letI := charts b.length_pos m
    letI := manifold b.length_pos m
    ∀ u v : TangentSpace 𝓘(ℝ,E) p,
      (ExplicitDisk.metric g b).inner p u v = g.tensor b (level p, IntrinsicDiameter.angular p)
        (mfderiv 𝓘(ℝ,E) 𝓘(ℝ) level p u, mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) IntrinsicDiameter.angular p u)
        (mfderiv 𝓘(ℝ,E) 𝓘(ℝ) level p v, mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) IntrinsicDiameter.angular p v)
  curvature : Everywhere A V b
  distance : Intrinsic g b d

omit [Nontrivial V] in
theorem of_coordinates {b : Schedule} (h : Everywhere A V b) :
    Result A V b b.L :=
  ⟨north_formula g b, south_formula g b, polar_germs g b,
    ExplicitDisk.metric_polar g b, h, ExplicitDisk.diameter g b⟩

theorem prescribed (hc : Covered A V) (hr : 1 < Module.rank ℝ V) :
    ∃ t₀ α c : ℝ, 0 < t₀ ∧ 0 < α ∧ 0 < c ∧ c < 1/2 ∧
      ∀ k : ℝ, 1 < k → ∀ δ : ℝ, 0 < δ → ∃ b : Schedule,
        b.start = t₀ ∧ b.rate = α ∧ b.c = c ∧ b.k = k ∧
          b.scale < δ ∧ Result A V b (π / k) := by
  obtain ⟨t₀,α,c,h₁,h₂,h₃,h₄,hb⟩ := CoveredPath.parameters hc hr
  refine ⟨t₀,α,c,h₁,h₂,h₃,h₄,?_⟩
  intro k hk δ hd
  obtain ⟨b,h₅,h₆,h₇,h₈,h₉,h⟩ := hb k hk δ hd
  refine ⟨b,h₅,h₆,h₇,h₈,h₉,?_⟩
  rw [← h₈]
  exact of_coordinates h

theorem two_thirds (hc : Covered A V) (hr : 1 < Module.rank ℝ V) :
    ∃ b : Schedule, Result A V b (2 * π / 3) ∧ π / 2 < 2 * π / 3 := by
  obtain ⟨_,_,_,_,_,_,_,hb⟩ := prescribed hc hr
  obtain ⟨b,_,_,_,_,_,h⟩ := hb (3/2) (by norm_num) 1 (by norm_num)
  rw [show π / (3/2) = 2 * π / 3 by ring] at h
  exact ⟨b,h,by linarith [Real.pi_pos]⟩

theorem almost_maximal (hc : Covered A V) (hr : 1 < Module.rank ℝ V) {η : ℝ}
    (he : 0 < η) :
    ∃ b : Schedule, Result A V b b.L ∧ b.scale < η ∧ π/2 < b.L ∧ π-η < b.L ∧ b.L < π := by
  obtain ⟨b,h,hh⟩ := CoveredPath.arbitrarily_close hc hr he
  exact ⟨b,of_coordinates h,hh⟩

#print axioms prescribed
#print axioms two_thirds
#print axioms almost_maximal
end Diameter.PropositionTwo
