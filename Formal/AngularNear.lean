import Formal.AngularBand

/-!
# Global near-minimizers for the marked double

The Riemannian distance is used as an infimum. A monotone smooth
reparametrization makes both tails constant without increasing the
length. Additivity of path length bounds the detour through *each*
point of the resulting global curve. No minimizing geodesic or regularity
of the angular coordinates at a pole is assumed.
-/
noncomputable section
open Real Filter Topology Set Module Bundle Manifold
open scoped RealInnerProductSpace ContDiff ENNReal
namespace Diameter.AngularProof
open MarkedDouble ExplicitDisk BandLimit
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1700000
set_option maxRecDepth 4200

section General
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {M : Type*} [MetricSpace M] [ChartedSpace F M]
  [∀ p : M, ENorm (TangentSpace 𝓘(ℝ,F) p)]
  [∀ p : M, ENormSMulClass ℝ (TangentSpace 𝓘(ℝ,F) p)]
  {x y : M} {δ : ℝ}

theorem short_detour
    (hd : ∀ p q : M, ENNReal.ofReal (dist p q) = riemannianEDist 𝓘(ℝ,F) p q)
    {c : ℝ → M} (hc : ContMDiff 𝓘(ℝ) 𝓘(ℝ,F) 1 c)
    (hx : ∀ t ≤ (0:ℝ), c t = x) (hy : ∀ t ≥ (1:ℝ), c t = y)
    (hl : pathELength 𝓘(ℝ,F) c 0 1 < ENNReal.ofReal (dist x y + δ)) (t : ℝ) :
    dist x (c t) + dist (c t) y < dist x y + δ := by
  have hi (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
      dist x (c s) + dist (c s) y < dist x y + δ := by
    have h₁ := riemannianEDist_le_pathELength hc.contMDiffOn (hx 0 le_rfl) rfl hs.1
    have h₂ := riemannianEDist_le_pathELength hc.contMDiffOn rfl (hy 1 le_rfl) hs.2
    apply (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (add_nonneg dist_nonneg dist_nonneg)).mp
    rw [ENNReal.ofReal_add dist_nonneg dist_nonneg,hd,hd]
    exact (add_le_add h₁ h₂).trans_lt (by rwa [pathELength_add hs.1 hs.2])
  rcases le_or_gt t 0 with h|h
  · rw [hx t h]
    simpa only [hx 0 le_rfl] using hi 0 ⟨le_rfl,zero_le_one⟩
  rcases le_or_gt t 1 with h'|h'
  · exact hi t ⟨h.le,h'⟩
  · rw [hy t h'.le]
    simpa only [hy 1 le_rfl] using hi 1 ⟨zero_le_one,le_rfl⟩

theorem approximate
    (hd : ∀ p q : M, ENNReal.ofReal (dist p q) = riemannianEDist 𝓘(ℝ,F) p q)
    (x y : M) (hδ : 0 < δ) :
    ∃ c : ℝ → M, ContMDiff 𝓘(ℝ) 𝓘(ℝ,F) 1 c ∧
      (∀ t ≤ (0:ℝ), c t = x) ∧ (∀ t ≥ (1:ℝ), c t = y) ∧
      pathELength 𝓘(ℝ,F) c 0 1 < ENNReal.ofReal (dist x y + δ) ∧
      ∀ t, dist x (c t) + dist (c t) y < dist x y + δ := by
  have hs : riemannianEDist 𝓘(ℝ,F) x y < ENNReal.ofReal (dist x y + δ) := by
    rw [← hd,ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg]
    exact lt_add_of_pos_right _ hδ
  obtain ⟨p,hx,hy,hp,hl,_,_⟩ :=
    exists_lt_locally_constant_of_riemannianEDist_lt hs zero_lt_one
  let c := p ∘ Real.smoothTransition
  have ht : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  have hc : ContMDiff 𝓘(ℝ) 𝓘(ℝ,F) 1 c := hp.comp (contMDiff_iff_contDiff.mpr ht)
  have h₁ (t : ℝ) (h : t ≤ 0) : c t = x := by
    simp only [c,Function.comp_apply,Real.smoothTransition.zero_of_nonpos h,hx]
  have h₂ (t : ℝ) (h : 1 ≤ t) : c t = y := by
    simp only [c,Function.comp_apply,Real.smoothTransition.one_of_one_le h,hy]
  have h₃ : pathELength 𝓘(ℝ,F) c 0 1 < ENNReal.ofReal (dist x y + δ) := by
    unfold c
    rw [pathELength_comp_of_monotoneOn zero_le_one (Real.smoothTransition.monotone.monotoneOn _)
      (ht.differentiable le_rfl).differentiableOn (hp.mdifferentiable le_rfl).mdifferentiableOn,
      Real.smoothTransition.zero,Real.smoothTransition.one]
    exact hl
  exact ⟨c,hc,h₁,h₂,h₃,short_detour hd hc h₁ h₂ h₃⟩

end General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] {m : Mark E} (g : Angular m) (b : Schedule)
  {δ γ : ℝ}

theorem near_curve (x y : Actual g b) (hδ : 0 < δ) :
    letI := charts b.length_pos m
    letI := manifold b.length_pos m
    letI : RiemannianBundle (fun p : Double E b.L => TangentSpace 𝓘(ℝ,E) p) :=
      ⟨(metric g b).toRiemannianMetric⟩
    ∃ c : ℝ → Double E b.L, ContMDiff 𝓘(ℝ) 𝓘(ℝ,E) 1 c ∧
      (∀ t ≤ (0:ℝ), c t = x) ∧ (∀ t ≥ (1:ℝ), c t = y) ∧
      pathELength 𝓘(ℝ,E) c 0 1 < ENNReal.ofReal (dist x y + δ) ∧
      ∀ t, dist x (show Actual g b from c t) + dist (show Actual g b from c t) y < dist x y + δ := by
  letI := charts b.length_pos m
  letI := manifold b.length_pos m
  letI := MarkedDouble.compact (E := E) b.L
  letI : RiemannianBundle (fun p : Double E b.L => TangentSpace 𝓘(ℝ,E) p) :=
    ⟨(metric g b).toRiemannianMetric⟩
  letI := geometry g b
  exact approximate (F := E) (M := Double E b.L) (realization g b).choose.dist_eq x y hδ

#print axioms approximate
#print axioms near_curve
end Diameter.AngularProof
