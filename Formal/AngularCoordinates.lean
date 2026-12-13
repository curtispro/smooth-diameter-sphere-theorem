import Formal.AngularTransverse
import Formal.QuotCheckMetric

/-!
# Curvature computed directly from the Riemannian metric

Read the coefficients of a smooth metric in the single fixed preferred
chart at a base point, using the tangent change of coordinates at nearby
points. The chart coefficients are evaluated on the model space. This
definition also works when the chart normally chosen at a nearby point
is different. The canonical curvature operator then involves only the
metric and Fréchet derivatives in that fixed chart.
-/

noncomputable section
open Real Filter Topology Set Module Bundle Manifold
open scoped RealInnerProductSpace ContDiff
namespace Diameter.AngularProof
open MarkedDouble PathConstants ExplicitDisk
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000

variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {m : Mark E} {g : Angular m} {b : Schedule}

theorem sec_germ {A B : E → SliceChart.Form E} {z : E}
    (h : A =ᶠ[𝓝 z] B) (X Y : E) :
    QuotCheck.sec A z X Y = QuotCheck.sec B z X Y := by
  have he : QuotCheck.gamma A =ᶠ[𝓝 z] QuotCheck.gamma B := by
    filter_upwards [eventually_eventually_nhds.mpr h] with q hq
    change A =ᶠ[𝓝 q] B at hq
    unfold QuotCheck.gamma
    rw [hq.eq_of_nhds,hq.fderiv_eq]
  have hD : fderiv ℝ (QuotCheck.gamma A) z = fderiv ℝ (QuotCheck.gamma B) z := he.fderiv_eq (𝕜 := ℝ)
  simp only [QuotCheck.sec, QuotCheck.num, QuotCheck.gram, QuotCheck.curvature,
    hD, he.eq_of_nhds, h.eq_of_nhds]

section Global
variable {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M]
  (A : ContMDiffRiemannianMetric 𝓘(ℝ,E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ,E) x))

/-- Cartesian coefficients of the given global metric in the preferred chart at x. -/
def coeffAt (x : M) (z : E) : SliceChart.Form E :=
  let y := (chartAt E x).symm z
  let T : E →L[ℝ] E := tangentCoordChange 𝓘(ℝ,E) x y y
  let G : SliceChart.Form E := A.inner y
  G.bilinearComp T T

theorem coeffAt_apply (x : M) (z U W : E) :
    coeffAt A x z U W =
      let y := (chartAt E x).symm z
      A.inner y (tangentCoordChange 𝓘(ℝ,E) x y y U) (tangentCoordChange 𝓘(ℝ,E) x y y W) := rfl

theorem coeffAt_base (x : M) (U W : E) :
    coeffAt A x (chartAt E x x) U W = A.inner x U W := by
  have e (Z : E) : tangentCoordChange 𝓘(ℝ,E) x x x Z = Z :=
    tangentCoordChange_self (mem_extChartAt_source _)
  rw [coeffAt_apply]
  dsimp only
  rw [(chartAt E x).left_inv (mem_chart_source _ _),e,e]

/-- The usual Riemann tensor over the Gram determinant, computed from
the global Riemannian metric in the fixed chart of the point. -/
def sectionAt (x : M) (U W : TangentSpace 𝓘(ℝ,E) x) :=
  QuotCheck.sec (coeffAt A x) (chartAt E x x) U W

def AllTangent : Prop :=
  ∀ x : M, ∀ P : Submodule ℝ (TangentSpace 𝓘(ℝ,E) x), finrank ℝ P = 2 →
    ∃ U W : TangentSpace 𝓘(ℝ,E) x, Submodule.span ℝ {U,W} = P ∧
      A.inner x U U * A.inner x W W - (A.inner x U W)^2 = 1 ∧
      1 < sectionAt A x U W
end Global

section Preferred
variable [FiniteDimensional ℝ E] [Nontrivial E]
    (g : Angular m) (b : Schedule) (x : Double E b.L)

theorem coeffAt_disk :
    letI := charts b.length_pos m
    letI := manifold b.length_pos m
    coeffAt (metric g b) x =ᶠ[𝓝 (chartAt E x x)]
      (if level x < b.L then N g b else S g b) := by
  letI := charts b.length_pos m
  letI := manifold b.length_pos m
  let A := pair g b
  let H := if level x < b.L then N g b else S g b
  have hc : ∀ᶠ y in 𝓝 x, ∀ U W : E, H (chartAt E x y) U W =
      (metric g b).inner y (tangentCoordChange 𝓘(ℝ,E) x y y U)
        (tangentCoordChange 𝓘(ℝ,E) x y y W) := by
    by_cases hx : level x < b.L
    · have hn (p : Double E b.L) (hp : level p < b.L) :
          chartAt E p = north E b.length_pos := if_pos hp
      filter_upwards [continuous_level.continuousAt.eventually (gt_mem_nhds hx)] with y hy U W
      have e (Z : E) : tangentCoordChange 𝓘(ℝ,E) x y y Z = Z := by
        rw [MetricRealization.coord_formula, (hn x hx).trans (hn y hy).symm,
          ← MetricRealization.coord_formula]
        exact tangentCoordChange_self (mem_extChartAt_source _)
      rw [e,e,hn x hx]
      change H _ U W = A.preferred b.length_pos y U W
      rw [MetricRealization.Pair.preferred,if_pos hy]
      simp only [H,if_pos hx]
      rfl
    · obtain ⟨f,hf,he⟩ := A.fixed_chart b.length_pos x
      rcases hf with ⟨h,_⟩ | ⟨_,h⟩
      · exact False.elim (hx h)
      have hs : chartAt E x = south b.length_pos m := if_neg hx
      filter_upwards [he] with y hy U W
      have hq := hy U W
      rw [h] at hq
      rw [hs]
      simp only [H,if_neg hx]
      exact hq
  have hx := mem_chart_source E x
  have ht := (chartAt E x).map_source hx
  have he : Tendsto (chartAt E x).symm (𝓝 (chartAt E x x)) (𝓝 x) := by
    have hs := (chartAt E x).symm.continuousAt ht
    rw [ContinuousAt,(chartAt E x).left_inv hx] at hs
    exact hs
  filter_upwards [he.eventually hc,(chartAt E x).open_target.mem_nhds ht] with z hz hzt
  ext U W
  have h := hz U W
  rw [(chartAt E x).right_inv hzt] at h
  exact h.symm

#print axioms coeffAt_disk
#print axioms coeffAt_base
#print axioms sec_germ
end Preferred
end Diameter.AngularProof
