import Formal.SuspensionBounds

/-!
# Arc lengths in the regular region of the spherical suspension

Use the angle and the final spherical label along each common arc.
Both integrals use exactly these two coordinate functions. No
distance comparison inside a restricted band is assumed.
-/
noncomputable section
open Real Filter Topology Set
open scoped RealInnerProductSpace ContDiff
namespace Diameter.Suspension
open MarkedDouble AngularProof BandLimit

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {m : Mark E} {γ ε : ℝ}

theorem trial_cost (b : Schedule) (hk : 1 < b.k) (he : 0 < ε)
    (h : Fits b.c b.k b.scale b.T γ ε) (a : Arc E) (ha : InBand a γ) :
    trial b a ≤ (1+ε) * cost b.c a ∧ cost b.c a ≤ (1+ε) * trial b a := by
  constructor
  · apply (trace a).length_compare (link_cont _) (radius_cont _ _ _)
      (by positivity) (one_div_pos.mpr b.hk).le
    · rw [mul_one]
      exact (one_div_le_one_div_of_le one_pos hk.le).trans (by simp [he.le])
    · intro t ht
      obtain ⟨_,_,hr,_,h₂⟩ := h.2 _ (ha t ht)
      exact ⟨hr.le,h₂⟩
  · apply (trace a).length_compare (radius_cont _ _ _) (link_cont _)
      (by positivity) zero_le_one
    · rw [← mul_div_assoc,mul_one,le_div_iff₀ b.hk,one_mul]
      exact h.1
    · intro t ht
      obtain ⟨_,hl,_,h₁,_⟩ := h.2 _ (ha t ht)
      exact ⟨hl.le,h₁⟩

theorem inf_cost {S : Set ℝ} {d H C R : ℝ} (hc : 0 < C)
    (hs : S.Nonempty) (hd : d = sInf S)
    (h : ∀ t ∈ S, H ≤ C * (t + R)) : H ≤ C * (d + R) := by
  rw [← div_le_iff₀' hc,← sub_le_iff_le_add,hd]
  apply le_csInf hs
  intro t ht
  exact sub_le_iff_le_add.mpr ((div_le_iff₀' hc).mpr (h t ht))

theorem approx_cost {d H C R : ℝ} (hc : 0 < C)
    (h : ∀ δ : ℝ, 0 < δ → H ≤ C * (d + δ + R)) : H ≤ C * (d + R) := by
  by_contra! hl
  have he := (lt_div_iff₀' hc).mpr hl
  obtain ⟨δ,hδ,hδ'⟩ := exists_between (sub_pos.mpr he)
  have ht := (div_le_iff₀' hc).mpr (h δ hδ)
  linarith

theorem D_bound (c : ℝ) (x y : Double E π) : D c x y ≤ π := by
  have hn := le_north c x y
  have hs := le_south c x y
  unfold north at hn
  unfold south at hs
  linarith

variable [FiniteDimensional ℝ E] [Nontrivial E]

theorem pole_bounds (g : Angular m) (b : Schedule) (hk : 1 < b.k) (x y : Double E π) :
    dist ((correspondence g b).symm x) ((correspondence g b).symm y) ≤ north x y / b.k ∧
    dist ((correspondence g b).symm x) ((correspondence g b).symm y) ≤ south x y / b.k := by
  let f := correspondence g b
  let P := actualPolar g b hk
  have ha (z : Double E π) : P.angle (f.symm z) = level z := by
    rw [show P.angle (f.symm z) = level (f (f.symm z)) from (angle_match _ _ hk _).symm,
      f.apply_symm_apply]
  have hn := dist_triangle_right (f.symm x) (f.symm y) P.N
  have hs := dist_triangle_right (f.symm x) (f.symm y) P.S
  rw [P.north,P.north,ha,ha,← mul_add] at hn
  rw [P.south,P.south,ha,ha,← mul_add] at hs
  have hp : P.scale = 1 / b.k := rfl
  rw [hp,one_div,inv_mul_eq_div] at hn hs
  exact ⟨hn,hs⟩

#print axioms trial_cost
#print axioms pole_bounds
end Diameter.Suspension
