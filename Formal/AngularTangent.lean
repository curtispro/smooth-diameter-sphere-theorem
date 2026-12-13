import Formal.AngularCoordinates
import Formal.AngularOpen
import Formal.RoundCheckPole

/-!
# Every actual tangent two-plane on the marked double

The sectional curvature operator in this statement takes only a global
Riemannian metric. No family of model curvatures is supplied to it. Its
coefficients are obtained by reading the metric in the preferred chart.
We check that operator on every tangent two-plane, including both centers.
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

theorem DiskPlanes.congr {H J : E → SliceChart.Form E} {z : E}
    (h : DiskPlanes H z) (e : J =ᶠ[𝓝 z] H) : DiskPlanes J z := by
  intro P hP
  obtain ⟨X,Y,hspan,hgram,hsec⟩ := h P hP
  refine ⟨X,Y,hspan,?_,?_⟩
  · unfold QuotCheck.gram
    rw [e.eq_of_nhds]
    exact hgram
  · rwa [sec_germ e]

variable [FiniteDimensional ℝ E] [Nontrivial E] {d : ℝ}

theorem center_planes (h : Verified g V b d) :
    DiskPlanes (PolePullback.form b : E → Bilin E) 0 := by
  intro P hP
  obtain ⟨X,Y,hspan,ho⟩ := two_basis P hP
  refine ⟨X,Y,hspan,?_,?_⟩
  · have hx : ‖X‖ = 1 := ho.1 0
    have hy : ‖Y‖ = 1 := ho.1 1
    have hxy : ⟪X,Y⟫ = 0 := ho.2 (show (0:Fin 2) ≠ 1 by decide)
    rw [QuotCheck.gram,PolePullback.zero]
    change ⟪X,X⟫ * ⟪Y,Y⟫ - ⟪X,Y⟫ ^ 2 = _
    rw [hxy,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,hx,hy]
    norm_num
  · rw [RoundCheck.cart_sec b X Y ho]
    exact h.curvature.2 X Y ho

variable [FiniteDimensional ℝ V]

theorem chart_planes (h : Verified g V b d) (x : Double E b.L) :
    letI := charts b.length_pos m
    letI := manifold b.length_pos m
    DiskPlanes (coeffAt (metric g b) x) (chartAt E x x) := by
  letI := charts b.length_pos m
  letI := manifold b.length_pos m
  refine DiskPlanes.congr ?_ (coeffAt_disk g b x)
  by_cases hx : level x < b.L
  · have he : chartAt E x = north E b.length_pos := if_pos hx
    have hn : ‖north E b.length_pos x‖ = level x := norm_fromNorth x hx
    rw [he, if_pos hx]
    rcases (show 0 ≤ level x from x.property.1.1).eq_or_lt with h₀ | h₀
    · rw [norm_eq_zero.mp (hn.trans h₀.symm)]
      exact (center_planes h).congr h.centers.1
    · exact open_disk h.curvature (by rw [hn]; exact ⟨h₀,hx⟩)
  · have he : chartAt E x = south b.length_pos m := if_neg hx
    have hp := (south_mem b.length_pos m x).mpr (b.length_pos.trans_le (le_of_not_gt hx))
    have hn : ‖south b.length_pos m x‖ = b.L - level x := norm_fromNorth (flip m x) hp
    have hl : level x = b.L := le_antisymm x.property.1.2 (le_of_not_gt hx)
    rw [hl,sub_self] at hn
    rw [he, if_neg hx,norm_eq_zero.mp hn]
    exact (center_planes h).congr h.centers.2

theorem all_tangent (h : Verified g V b d) :
    letI := charts b.length_pos m
    letI := manifold b.length_pos m
    AllTangent (metric g b) := by
  letI := charts b.length_pos m
  letI := manifold b.length_pos m
  intro x P hP
  obtain ⟨X,Y,hspan,hgram,hsec⟩ := chart_planes h x P hP
  refine ⟨X,Y,hspan,?_,hsec⟩
  unfold QuotCheck.gram at hgram
  rw [coeffAt_base,coeffAt_base,coeffAt_base] at hgram
  exact hgram

theorem actual_metric (g : Angular m) (hd : finrank ℝ E = finrank ℝ V + 1)
    (hm : 2 ≤ finrank ℝ V) (hp : Positive g V) {η : ℝ} (he : 0 < η) :
    ∃ b : Schedule, b.scale < η ∧ π/2 < b.L ∧ π - η < b.L ∧ b.L < π ∧
      Intrinsic g b b.L ∧
        (letI := charts b.length_pos m
         letI := manifold b.length_pos m
         AllTangent (metric g b)) := by
  obtain ⟨b,h,h₁,h₂,h₃,h₄⟩ := almost_maximal g hd hm hp he
  exact ⟨b,h₁,h₂,h₃,h₄,h.distance,all_tangent h⟩

#print axioms center_planes
#print axioms chart_planes
#print axioms all_tangent
#print axioms actual_metric
end Diameter.AngularProof
