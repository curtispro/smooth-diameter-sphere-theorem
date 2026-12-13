import Formal.QuotCheckAtlas
import Formal.TwistInverse

/-!
# From local metric calculations to the global sphere curvature test

One sphere parametrization through each point suffices. Stationary
parametrizations cannot pass the positive metric test. Dimension and
the local inverse theorem give the full coordinate change.
-/
noncomputable section
open Filter Topology Module
open scoped RealInnerProductSpace ContDiff
namespace Diameter.QuotCheck
open MetricPath
variable {E V W : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {g : Tensor E} {ψ : W → E} {p : W}

def PointTest (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (g : Tensor E) (z : E) : Prop :=
  ∀ (φ : V → E), parametrized φ → φ 0 = z →
    ∀ {t : ℝ} {G : ℝ × V → SliceChart.Form V},
    (∀ᶠ v in 𝓝 (0:V), G (t,v) = coord g φ v) →
    (∀ X Y, G (t,0) X Y = ⟪X,Y⟫) →
    ∀ {C : ℝ × V → SliceChart.Coeff V} {S : ℝ × V → SliceChart.Endo V},
    SliceChart.Regular G C S (t,0) →
    ∀ X Y : V, Orthonormal ℝ ![X,Y] → 0 < ⟪SliceChart.sliceCurvature C (t,0) X Y Y,X⟫

theorem curved_of_points (h : ∀ z : E, ‖z‖ = 1 → PointTest V g z) : Curved V g := by
  intro φ hφ t G he hn C S hr X Y hxy
  exact h _ hφ.2.self_of_nhds φ hφ rfl he hn hr X Y hxy

variable [FiniteDimensional ℝ W] [FiniteDimensional ℝ V] [FiniteDimensional ℝ E]
  [Nontrivial V] [Nontrivial W]

theorem chart_test
    (hd : finrank ℝ V = finrank ℝ W) (hd' : finrank ℝ E = finrank ℝ W + 1)
    (hψ : ContDiffAt ℝ ∞ ψ p) (hy : ∀ᶠ q in 𝓝 p, ‖ψ q‖ = 1)
    (ha : MetricNear (tensorCoord g ψ) p)
    (hk : ∀ X Y, 0 < gram (tensorCoord g ψ) p X Y → 0 < sec (tensorCoord g ψ) p X Y) :
    PointTest V g (ψ p) := by
  intro φ hφ hc t G he hn C S hr X Y ho
  obtain ⟨R,hR,hs,hi⟩ :=
    TwistMetric.sphere_inverse hψ hy (coord_injective ha.self_of_nhds) hd'
  obtain ⟨F,h₀,hf,hp⟩ := transition hψ hφ hc hR hs hi he
  apply test_transfer hd hr hn hf hp _ _ X Y ho
  · rwa [h₀]
  · rwa [h₀]

#print axioms chart_test
#print axioms curved_of_points
end Diameter.QuotCheck
