import Formal.AngularNear
import Formal.SuspensionCost

/-!
# The pole alternative does not require a minimizing geodesic

For a curve whose length is less than d(x,y)+δ, any visit to a cap
gives a route through that pole costing at most d(x,y)+δ+2γ. Here γ
is an angle and the meridian scale is at most one. Otherwise the same
curve stays in the closed regular band at every real parameter.
-/
noncomputable section
open Real Filter Topology Set Module Bundle Manifold
open scoped RealInnerProductSpace ContDiff ENNReal
namespace Diameter.Suspension
open MarkedDouble ExplicitDisk BandLimit AngularProof
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1700000
set_option maxRecDepth 4200
variable {δ γ : ℝ}

section General
variable {X : Type*} [MetricSpace X]

theorem detour_escape (P : Polar X) (hγ : 0 < γ) (x y z : X)
    (hd : dist x z + dist z y < dist x y + δ) (hout : P.angle z ∉ band γ) :
    dist x P.N + dist y P.N ≤ dist x y + δ + 2*γ ∨
    dist x P.S + dist y P.S ≤ dist x y + δ + 2*γ := by
  have hp (p : X) (h : dist z p ≤ γ) :
      dist x p + dist y p ≤ dist x y + δ + 2*γ := by
    have hy := dist_triangle y z p
    rw [dist_comm y z] at hy
    linarith only [dist_triangle x z p,hy,hd,h]
  have ha := mul_le_of_le_one_left hγ.le P.le_one
  by_cases hn : P.angle z ≤ γ
  · left
    apply hp
    rw [P.north]
    exact (mul_le_mul_of_nonneg_left hn P.pos.le).trans ha
  · right
    have hs : π - P.angle z ≤ γ := by
      by_contra! h
      exact hout ⟨le_of_not_ge hn,by linarith⟩
    apply hp
    rw [P.south]
    exact (mul_le_mul_of_nonneg_left hs P.pos.le).trans ha

end General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] {m : Mark E} (g : Angular m) (b : Schedule)
  (hk : 1 < b.k)

theorem back_north (x : Double E π) :
    dist ((correspondence g b).symm x) (actualPolar g b hk).N = level x / b.k := by
  rw [(actualPolar g b hk).north,← angle_match g b hk,Equiv.apply_symm_apply]
  change 1 / b.k * level x = _
  ring

theorem back_south (x : Double E π) :
    dist ((correspondence g b).symm x) (actualPolar g b hk).S = (π - level x) / b.k := by
  rw [(actualPolar g b hk).south,← angle_match g b hk,Equiv.apply_symm_apply]
  change 1 / b.k * (π - level x) = _
  ring

include hk in
theorem cap_visit (hγ : 0 < γ) (x y : Double E π) (z : Actual g b)
    (hd : dist ((correspondence g b).symm x) z + dist z ((correspondence g b).symm y) <
      dist ((correspondence g b).symm x) ((correspondence g b).symm y) + δ)
    (hout : b.k * level (show Double E b.L from z) ∉ band γ) :
    north x y / b.k ≤ dist ((correspondence g b).symm x) ((correspondence g b).symm y) + δ + 2*γ ∨
    south x y / b.k ≤ dist ((correspondence g b).symm x) ((correspondence g b).symm y) + δ + 2*γ := by
  have h := detour_escape (actualPolar g b hk) hγ _ _ z hd hout
  rw [back_north g b hk,back_north g b hk,back_south g b hk,back_south g b hk,
    ← add_div,← add_div] at h
  exact h

include hk in
theorem near_band (hγ : 0 < γ) (x y : Double E π) (hδ : 0 < δ) :
    letI := charts b.length_pos m
    letI := manifold b.length_pos m
    letI : RiemannianBundle (fun p : Double E b.L => TangentSpace 𝓘(ℝ,E) p) :=
      ⟨(metric g b).toRiemannianMetric⟩
    north x y / b.k ≤ dist ((correspondence g b).symm x) ((correspondence g b).symm y) + δ + 2*γ ∨
    south x y / b.k ≤ dist ((correspondence g b).symm x) ((correspondence g b).symm y) + δ + 2*γ ∨
    ∃ c : ℝ → Double E b.L, ContMDiff 𝓘(ℝ) 𝓘(ℝ,E) 1 c ∧
      (∀ t ≤ (0:ℝ), c t = (correspondence g b).symm x) ∧
      (∀ t ≥ (1:ℝ), c t = (correspondence g b).symm y) ∧
      pathELength 𝓘(ℝ,E) c 0 1 <
        ENNReal.ofReal (dist ((correspondence g b).symm x) ((correspondence g b).symm y) + δ) ∧
      ∀ t, b.k * level (c t) ∈ band γ := by
  letI := charts b.length_pos m
  letI := manifold b.length_pos m
  letI : RiemannianBundle (fun p : Double E b.L => TangentSpace 𝓘(ℝ,E) p) :=
    ⟨(metric g b).toRiemannianMetric⟩
  obtain ⟨c,hc,hx,hy,hl,hs⟩ :=
    near_curve g b ((correspondence g b).symm x) ((correspondence g b).symm y) hδ
  by_cases h : ∀ t, b.k * level (c t) ∈ band γ
  · exact Or.inr (Or.inr ⟨c,hc,hx,hy,hl,h⟩)
  obtain ⟨t,ht⟩ := not_forall.mp h
  rcases cap_visit g b hk hγ x y (c t) (hs t) ht with h₁|h₂
  · exact Or.inl h₁
  exact Or.inr (Or.inl h₂)

#print axioms detour_escape
#print axioms cap_visit
#print axioms near_band
end Diameter.Suspension
