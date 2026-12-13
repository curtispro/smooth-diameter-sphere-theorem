import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Adapted bases for arbitrary two-planes

Use ℝ × E as a vector space, with radial component in ℝ and angular component
in E. The squared geometric length is a² + ‖z‖², independently of any default
product norm. The argument includes radial planes, where the second angular
component vanishes. Only the plane itself needs to be finite-dimensional.
-/
open Module
open scoped RealInnerProductSpace
noncomputable section
namespace Diameter.Planes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem nonzero_kernel {V : Type*} [AddCommGroup V] [Module ℝ V]
    (hV : 1 < Module.rank ℝ V) (f : V →ₗ[ℝ] ℝ) :
    ∃ v : V, f v = 0 ∧ v ≠ 0 := by
  have hk : LinearMap.ker f ≠ ⊥ := by
    intro h
    have hle := f.lift_rank_le_of_injective (LinearMap.ker_eq_bot.mp h)
    exact hV.not_ge (by simpa using hle)
  obtain ⟨v, hv, hv'⟩ := (Submodule.ne_bot_iff _).mp hk
  exact ⟨v, LinearMap.mem_ker.mp hv, hv'⟩

private theorem unit_norm {v : E} (hv : v ≠ 0) : ‖‖v‖⁻¹ • v‖ = 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hv)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

/-- A unit angular vector perpendicular to X, even when z = 0. -/
theorem unit_perpendicular (hE : 1 < Module.rank ℝ E) {X z : E} (ho : ⟪X,z⟫ = 0) :
    ∃ Y : E, ‖Y‖ = 1 ∧ ⟪X,Y⟫ = 0 ∧ ‖z‖ • Y = z := by
  by_cases hz : z = 0
  · obtain ⟨v, hv, hv'⟩ := nonzero_kernel hE (innerₗ E X)
    change ⟪X,v⟫ = 0 at hv
    exact ⟨‖v‖⁻¹ • v, unit_norm hv', by rw [real_inner_smul_right, hv, mul_zero], by simp [hz]⟩
  · exact ⟨‖z‖⁻¹ • z, unit_norm hz, by rw [real_inner_smul_right, ho, mul_zero],
      smul_inv_smul₀ (norm_ne_zero_iff.mpr hz) _⟩

/-- A plane intersects the angular hyperplane in a nonzero vector. -/
theorem angular_unit (P : Submodule ℝ (ℝ × E)) (hP : finrank ℝ P = 2) :
    ∃ X : E, ‖X‖ = 1 ∧ (0,X) ∈ P := by
  have hdim : 1 < Module.rank ℝ P :=
    one_lt_rank_of_one_lt_finrank (by rw [hP]; decide)
  obtain ⟨⟨⟨a,v⟩, hv⟩, ha, hn⟩ := nonzero_kernel hdim ((LinearMap.fst ℝ ℝ E).comp P.subtype)
  change a = 0 at ha
  subst a
  have hv' : v ≠ 0 := by
    intro h
    apply hn
    exact Subtype.ext (Prod.ext rfl h)
  refine ⟨‖v‖⁻¹ • v, unit_norm hv', ?_⟩
  simpa only [Prod.smul_mk, smul_zero] using P.smul_mem (‖v‖⁻¹) hv

/-- Pick a unit vector of P perpendicular to the pure angular vector (0,X).
The normalizing factor is computed explicitly for the geometric product. -/
theorem transverse_unit (hE : 1 < Module.rank ℝ E)
    (P : Submodule ℝ (ℝ × E)) (hP : finrank ℝ P = 2) (X : E) :
    ∃ (Y : E) (a b : ℝ), ‖Y‖ = 1 ∧ ⟪X,Y⟫ = 0 ∧
      a^2 + b^2 = 1 ∧ 0 ≤ b ∧ (a,b • Y) ∈ P := by
  have hdim : 1 < Module.rank ℝ P :=
    one_lt_rank_of_one_lt_finrank (by rw [hP]; decide)
  obtain ⟨⟨⟨u,z⟩, hz⟩, ho, hn⟩ := nonzero_kernel hdim
    ((innerₗ E X).comp ((LinearMap.snd ℝ ℝ E).comp P.subtype))
  change ⟪X,z⟫ = 0 at ho
  obtain ⟨Y, hY, hXY, hzy⟩ := unit_perpendicular hE ho
  have hs : 0 < u^2 + ‖z‖^2 := by
    by_cases hu : u = 0
    · have hz' : z ≠ 0 := by
        intro h
        exact hn (Subtype.ext (Prod.ext hu h))
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (norm_pos_iff.mpr hz'))
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hu) (sq_nonneg _)
  let R := Real.sqrt (u^2 + ‖z‖^2)
  have hR : 0 < R := Real.sqrt_pos.mpr hs
  have hRs : R^2 = u^2 + ‖z‖^2 := Real.sq_sqrt hs.le
  refine ⟨Y, u/R, ‖z‖/R, hY, hXY, ?_, by positivity, ?_⟩
  · rw [div_pow, div_pow, ← add_div, hRs, div_self hs.ne']
  · have heq : (u/R, (‖z‖/R) • Y) = R⁻¹ • (u,z) := by
      rw [Prod.smul_mk, smul_eq_mul, div_eq_inv_mul, div_eq_inv_mul, mul_smul, hzy]
    rw [heq]
    exact P.smul_mem _ hz

theorem angular_frame {X Y : E} (hX : ‖X‖ = 1) (hY : ‖Y‖ = 1) (hXY : ⟪X,Y⟫ = 0) :
    Orthonormal ℝ ![X,Y] := by
  rw [orthonormal_iff_ite]
  have hYX : ⟪Y,X⟫ = 0 := by rw [real_inner_comm, hXY]
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [real_inner_self_eq_norm_sq, hX, hY, hXY, hYX]

theorem basis_independent {X Y : E} {a b : ℝ}
    (hX : ‖X‖ = 1) (hY : ‖Y‖ = 1) (hXY : ⟪X,Y⟫ = 0) (hab : a^2 + b^2 = 1) :
    LinearIndependent ℝ ![((0 : ℝ),X), (a,b • Y)] := by
  rw [linearIndependent_fin2]
  constructor
  · change (a,b • Y) ≠ (0,0)
    intro h
    have ha : a = 0 := congrArg Prod.fst h
    have hb : b • Y = 0 := congrArg Prod.snd h
    have hYn : Y ≠ 0 := norm_ne_zero_iff.mp (by rw [hY]; exact one_ne_zero)
    have hb0 := (smul_eq_zero.mp hb).resolve_right hYn
    simp [ha, hb0] at hab
  · intro c
    change c • (a,b • Y) ≠ ((0 : ℝ),X)
    intro h
    have h' : c • (b • Y) = X := congrArg Prod.snd h
    have hh : ⟪X, c • (b • Y)⟫ = 0 := by
      rw [real_inner_smul_right, real_inner_smul_right, hXY, mul_zero, mul_zero]
    simp [h', real_inner_self_eq_norm_sq, hX] at hh

/-- The normalized basis required for the oblique curvature estimate.
The coefficient b can be zero, in which case the second vector is radial. -/
theorem plane_basis (hE : 1 < Module.rank ℝ E)
    (P : Submodule ℝ (ℝ × E)) (hP : finrank ℝ P = 2) :
    ∃ (X Y : E) (a b : ℝ), Orthonormal ℝ ![X,Y] ∧ a^2 + b^2 = 1 ∧ 0 ≤ b ∧
      LinearIndependent ℝ ![((0 : ℝ),X), (a,b • Y)] ∧
      Submodule.span ℝ {((0 : ℝ),X), (a,b • Y)} = P := by
  obtain ⟨X,hX,hXP⟩ := angular_unit P hP
  obtain ⟨Y,a,b,hY,hXY,hab,hb,hYP⟩ := transverse_unit hE P hP X
  have hi := basis_independent hX hY hXY hab
  refine ⟨X,Y,a,b,angular_frame hX hY hXY,hab,hb,hi,?_⟩
  letI : FiniteDimensional ℝ P := FiniteDimensional.of_finrank_pos (by rw [hP]; decide)
  apply Submodule.eq_of_le_of_finrank_eq
  · exact Submodule.span_le.mpr (Set.pair_subset_iff.mpr ⟨hXP,hYP⟩)
  · rw [hP]
    have hrange : Set.range ![((0 : ℝ),X), (a,b • Y)] = {((0 : ℝ),X), (a,b • Y)} := by
      ext p
      simp [or_comm]
    have hdim := finrank_span_eq_card hi
    rw [hrange] at hdim
    simpa using hdim


/-- Expansion for the symmetric curvature form with the first unit vector fixed.
Only its radial-angular symmetry is used. -/
theorem oblique_expansion (B : (ℝ × E) →ₗ[ℝ] (ℝ × E) →ₗ[ℝ] ℝ)
    (Y : E) (a b : ℝ) (hsym : B (1,0) (0,Y) = B (0,Y) (1,0)) :
    B (a,b • Y) (a,b • Y) =
      a^2 * B (1,0) (1,0) + 2*a*b * B (1,0) (0,Y) + b^2 * B (0,Y) (0,Y) := by
  have h : (a,b • Y) = a • ((1 : ℝ),(0 : E)) + b • ((0 : ℝ),Y) := by
    simp [Prod.smul_mk]
  rw [h]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hsym]
  ring

/-- Reduction of positivity on all planes to the signed scalar comparison.
B X is the bilinear curvature form after fixing the angular direction X.
The geometric identification of K with its value on a unit frame is explicit. -/
theorem positive_on_planes (hE : 1 < Module.rank ℝ E)
    (K : Submodule ℝ (ℝ × E) → ℝ) (B : E → (ℝ × E) →ₗ[ℝ] (ℝ × E) →ₗ[ℝ] ℝ)
    (hsym : ∀ X Y, B X (1,0) (0,Y) = B X (0,Y) (1,0))
    (hsec : ∀ (X Y : E) (a b : ℝ), Orthonormal ℝ ![X,Y] → a^2 + b^2 = 1 →
      K (Submodule.span ℝ {((0 : ℝ),X), (a,b • Y)}) = B X (a,b • Y) (a,b • Y))
    (htest : ∀ (X Y : E) (a b : ℝ), Orthonormal ℝ ![X,Y] → a^2 + b^2 = 1 → 0 ≤ b →
      0 < a^2 * B X (1,0) (1,0) + 2*a*b * B X (1,0) (0,Y) + b^2 * B X (0,Y) (0,Y))
    (P : Submodule ℝ (ℝ × E)) (hP : finrank ℝ P = 2) : 0 < K P := by
  obtain ⟨X,Y,a,b,hXY,hab,hb,_,hspan⟩ := plane_basis hE P hP
  rw [← hspan, hsec X Y a b hXY hab, oblique_expansion _ Y a b (hsym X Y)]
  exact htest X Y a b hXY hab hb

end Diameter.Planes
