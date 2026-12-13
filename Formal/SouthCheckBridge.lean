import Formal.SouthCheckComparison
import Formal.SouthCheckSmooth
import Formal.SouthCheckLocal
import Formal.SouthCheckPath
import Formal.AngularGram

/-! Coordinate sectional curvature on the cap. The metric is only required
to agree locally with the actual connection metric in a group chart.
No connection, bracket, sectional or curvature identities are inputs. -/
noncomputable section
open Filter Topology
open scoped Quaternion RealInnerProductSpace ContDiff
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 5000
namespace Diameter.SouthCheck.Bundle
open Lift Round DoubleWarp QuotCheck
open SliceChart (Form)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {v : E × Vertical → ℍ} {G : E × Vertical → Form (E × Vertical)}
local notation "T" => E × Vertical

section General
variable (B : E → One E Vertical) (z : ℝ) (g : E) (hb : ContDiffAt ℝ ∞ B 0)
    (e A : ℝ)
local notation "P" => atCenter B z g hb
local notation "R" => Round.radius P e A

omit [FiniteDimensional ℝ E] in
theorem realizes (he : 0 < e) (hm : MetricNear G 0) (h0 : v 0 = 1)
    (hs : ∀ᶠ p in 𝓝 (0:E), ContDiffAt ℝ ∞ B p)
    (hv : ∀ᶠ q in 𝓝 0, Fiber v q)
    (hi : ∀ᶠ q in 𝓝 0, project (v q) = q.2)
    (hg : ∀ᶠ q in 𝓝 0, ∀ U W, G q U W = Lift.metric B R q.1 (v q)
      (U.1,fderiv ℝ v q U) (W.1,fderiv ℝ v q W)) :
    Coordinate.Realizes P e A G (F B R v) := by
  have ht : Tendsto (@Prod.fst E Vertical) (𝓝 0) (𝓝 0) := continuousAt_fst
  have hsq : ∀ᶠ q : T in 𝓝 0, 0 < heightSq 1 q.1 := by
    have hc : Continuous (heightSq 1 : E → ℝ) :=
      continuous_const.sub (continuous_id.inner continuous_id)
    exact ht.eventually (hc.continuousAt.eventually (lt_mem_nhds
      (by simp [heightSq] : 0 < heightSq 1 (0:E))))
  have ht' := re_pos hv.self_of_nhds.1.continuousAt h0
  have hr := regular B z g hb e A
  have hv' := eventually_eventually_nhds.mpr hv
  have horth : ∀ᶠ q in 𝓝 0, ∀ x y,
      G q (F B R v x q) (F B R v y q) = CapKoszul.pair x y := by
    filter_upwards [hsq,hv',ht',hg] with q h₁ h₂ h₃ h₄
    intro x y
    rw [h₄]
    change Lift.metric B R q.1 (v q) (Dgraph v q (F B R v x q))
      (Dgraph v q (F B R v y q)) = _
    rw [pushes B R h₃.ne' h₂,pushes B R h₃.ne' h₂]
    exact metric_eq B R q.1 _ h₁ h₂.self_of_nhds.2.1 (hr _ he) x y
  have hl : ∀ᶠ q in 𝓝 0, ∀ x y, Coordinate.lie (F B R v) q x y =
      F B R v (coeffs B P e A q.1 (v q) x y) q := by
    filter_upwards [hsq,ht.eventually hs,hv',ht'] with q h₁ h₂ h₃ h₄
    exact F_lie h₁ h₂ (hr _ he) h₄.ne' h₃
  refine ⟨hm,?_,horth,spans B R v h0 (hr _ he),?_,?_⟩
  · filter_upwards [hsq,ht.eventually hs,hv] with q h₁ h₂ h₃
    exact F_smooth h₁ h₂ (radius_smooth h₁ P e A) (hr _ he) h₃
  · intro x y
    rw [hl.self_of_nhds,h0]
    change F B R v (coeffs B P e A 0 1 x y) 0 = _
    rw [center_coeffs]
  · intro a
    have hz := track_zero B z g hb e A a
    have hc := track_velocity B z g hb e A h0 a
    refine ⟨track B z g hb e A a,hz,hc,?_⟩
    intro x y w
    have hu : Tendsto (track B z g hb e A a) (𝓝 0) (𝓝 0) := hz ▸ hc.continuousAt
    apply (deriv_along B z g hb e A he a x y w).congr_of_eventuallyEq
    filter_upwards [hu.eventually hl,hu.eventually horth,track_unit B z g hb e A h0 hv hi a]
      with t h₁ h₂ h₃
    simp only [Coordinate.bracket,h₁,h₂,h₃]
    rfl

end General

theorem positive {a e A : ℝ} (ha : 0 < a) (he : 0 < e) (hp : PositiveCap E ha e A)
    (s : Params E) (hs : s ∈ values) (hm : MetricNear G 0) (h0 : v 0 = 1)
    (hv : ∀ᶠ q in 𝓝 0, ContDiffAt ℝ ∞ v q ∧ ‖v q‖ = 1 ∧
      ∀ X, project (fderiv ℝ v q X) = X.2)
    (hi : ∀ᶠ q in 𝓝 0, project (v q) = q.2)
    (hg : ∀ᶠ q in 𝓝 0, ∀ U W, G q U W = Lift.metric (potential a s)
      (Round.radius (capData ha s hs) e A) q.1 (v q)
      (U.1,fderiv ℝ v q U) (W.1,fderiv ℝ v q W)) :
    ∀ X Y, 0 < gram G 0 X Y → 0 < num G 0 X Y := by
  have h := realizes (potential a s) (-s.2.1.2.re) s.2.2.2
    (fixed_index (potential_smooth ha s hs)) e A he hm h0 (nearby_potential ha s hs) hv hi hg
  apply positive_of_unit hm
  intro X Y
  obtain ⟨x,rfl⟩ := h.onto X
  obtain ⟨y,rfl⟩ := h.onto Y
  intro hx hy hxy
  simp only [h.hp.self_of_nhds,CapKoszul.pair,real_inner_self_eq_norm_sq] at hx hy hxy
  rw [h.equal]
  exact hp s hs _ _ _ _ hx hy hxy

#print axioms realizes
#print axioms positive
end Diameter.SouthCheck.Bundle
