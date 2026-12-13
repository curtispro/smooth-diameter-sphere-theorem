import Formal.EndCheckCurvature
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# The quotient metric at a fixed pole

Write L(z) for the adjoint of the infinitesimal orbit map K_z, using
the ordinary Euclidean scalar product in Cartesian coordinates. For a
linear orthogonal action L is bilinear and alternating in z and X.
If B is the base metric operator, the product quotient metric operator
is the inverse of B⁻¹ + μ L(z)†L(z), where μ is inverse squared radius.
We use this exact operator and show that its second derivatives enter
the curvature with a favorable sign even if μ is variable.
-/
noncomputable section
open Real Set Filter Topology
open scoped ContDiff RealInnerProductSpace InnerProduct
namespace Diameter.EndCheck
open Return

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
abbrev Op (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] E
abbrev Action (E V : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] := E →L[ℝ] E →L[ℝ] V
variable {f : ℝ → ℝ} {μ : E → ℝ} (L : Action E V)

def op (f : ℝ → ℝ) (z : E) : Op E :=
  let I := ContinuousLinearMap.id ℝ E
  I + correction f ‖z‖ • ((innerSL ℝ z).smulRight z) -
    (correction f ‖z‖ * ⟪z,z⟫) • I

theorem op_inner (f : ℝ → ℝ) (z X Y : E) :
    ⟪op f z X,Y⟫ = cart f z X Y := by
  simp only [op,cart_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply,
    ContinuousLinearMap.id_apply,inner_add_left,inner_sub_left,real_inner_smul_left]
  ring

theorem op_symm (f : ℝ → ℝ) (z X Y : E) : ⟪op f z X,Y⟫ = ⟪X,op f z Y⟫ := by
  rw [real_inner_comm (op f z Y) X,op_inner,op_inner,cart_symm]

@[simp] theorem op_zero (f : ℝ → ℝ) :
    op f (0:E) = ContinuousLinearMap.id ℝ E := by
  ext X
  simp [op]

theorem op_smooth (hf : ContDiff ℝ ∞ f) (hp : Pole f) :
    ContDiff ℝ ∞ (op f : E → Op E) := by
  have h := correction_regular hf hp
  have hh : ContDiff ℝ ∞ (fun z : E => correction f ‖z‖) := h.2.radial h.1
  have hi : ContDiff ℝ ∞ (fun z : E => innerSL ℝ z) := (innerSL ℝ).contDiff
  have h0 : ContDiff ℝ ∞ (fun _ : E => ContinuousLinearMap.id ℝ E) := contDiff_const
  have hn : ContDiff ℝ ∞ (fun z : E => ⟪z,z⟫) := contDiff_id.inner ℝ contDiff_id
  unfold op
  exact (h0.add (hh.smul (hi.smulRight contDiff_id))).sub ((hh.mul hn).smul h0)

def Positive (B : Op E) := ∀ X : E, X ≠ 0 → 0 < ⟪B X,X⟫
def Symmetric (B : Op E) := ∀ X Y : E, ⟪B X,Y⟫ = ⟪X,B Y⟫

theorem op_positive (hf : ContDiff ℝ ∞ f) (hp : Pole f) :
    ∀ᶠ z : E in 𝓝 0, Positive (op f z) := by
  filter_upwards [cart_pos_near (E := E) hf hp] with z hz X hX
  rw [op_inner]; exact hz X hX

theorem Positive.inv [FiniteDimensional ℝ E] {B : Op E} (h : Positive B) :
    B.IsInvertible := by
  have hi : Function.Injective B := by
    intro x y he
    by_contra hxy
    have hp := h _ (sub_ne_zero.mpr hxy)
    rw [map_sub,he,sub_self,inner_zero_left] at hp
    exact (lt_irrefl _) hp
  exact ⟨(LinearEquiv.ofInjectiveEndo B.toLinearMap hi).toContinuousLinearEquiv,rfl⟩

theorem undo {B : Op E} (h : B.IsInvertible) (X : E) : B (B.inverse X) = X :=
  (h.inverse_apply_eq.mp rfl).symm

theorem undo' {B : Op E} (h : B.IsInvertible) (X : E) : B.inverse (B X) = X :=
  h.inverse_apply_eq.mpr rfl

theorem Positive.inverse [FiniteDimensional ℝ E] {B : Op E} (h : Positive B) :
    Positive B.inverse := by
  intro X hx
  have hne : B.inverse X ≠ 0 := by
    intro hc
    apply hx
    rw [← undo h.inv X,hc,map_zero]
  have hp := h _ hne
  rwa [undo h.inv, real_inner_comm] at hp

theorem Symmetric.inverse {B : Op E} (h : Symmetric B) (hi : B.IsInvertible) :
    Symmetric B.inverse := by
  intro X Y
  have he := h (B.inverse X) (B.inverse Y)
  rw [undo hi,undo hi] at he
  exact he.symm

section Quotient
variable [CompleteSpace E] [CompleteSpace V]

def co (f : ℝ → ℝ) (μ : E → ℝ) (L : Action E V) (z : E) : Op E :=
  (op f z).inverse + μ z • ((L z)†).comp (L z)

def met (f : ℝ → ℝ) (μ : E → ℝ) (L : Action E V) (z : E) : Op E :=
  (co f μ L z).inverse

def entry (f : ℝ → ℝ) (μ : E → ℝ) (L : Action E V) (X Y z : E) :=
  ⟪met f μ L z X,Y⟫

@[simp] theorem co_zero (f : ℝ → ℝ) (μ : E → ℝ) :
    co f μ L 0 = ContinuousLinearMap.id ℝ E := by
  simp [co]

@[simp] theorem met_zero (f : ℝ → ℝ) (μ : E → ℝ) :
    met f μ L 0 = ContinuousLinearMap.id ℝ E := by simp [met]

theorem co_inner (f : ℝ → ℝ) (μ : E → ℝ) (z X Y : E) :
    ⟪co f μ L z X,Y⟫ = ⟪(op f z).inverse X,Y⟫ + μ z * ⟪L z X,L z Y⟫ := by
  simp only [co,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply,inner_add_left,real_inner_smul_left,
    ContinuousLinearMap.adjoint_inner_left]

theorem co_positive [FiniteDimensional ℝ E] {z : E}
    (h : Positive (op f z)) (hμ : 0 ≤ μ z) : Positive (co f μ L z) := by
  intro X hx
  rw [co_inner]
  exact add_pos_of_pos_of_nonneg (h.inverse X hx) (mul_nonneg hμ real_inner_self_nonneg)

theorem co_symm [FiniteDimensional ℝ E] {z : E}
    (h : Positive (op f z)) : Symmetric (co f μ L z) := by
  have hh : Symmetric (op f z) := op_symm f z
  intro X Y
  rw [real_inner_comm (co f μ L z Y) X,co_inner,co_inner,hh.inverse h.inv X Y,
    real_inner_comm ((op f z).inverse Y) X,real_inner_comm (L z X) (L z Y)]

theorem co_smooth (hf : ContDiff ℝ ∞ f) (hp : Pole f)
    (hm : ContDiffAt ℝ ∞ μ 0) : ContDiffAt ℝ ∞ (co f μ L) 0 := by
  have h0 : (op f (0:E)).IsInvertible := by
    rw [op_zero]; exact ⟨ContinuousLinearEquiv.refl ℝ E,rfl⟩
  have hb : ContDiffAt ℝ ∞ (fun z : E => (op f z).inverse) 0 :=
    h0.contDiffAt_map_inverse.comp (0:E) (op_smooth hf hp).contDiffAt
  let a : (E →L[ℝ] V) ≃ₗᵢ[ℝ] (V →L[ℝ] E) := ContinuousLinearMap.adjoint
  have ha : ContDiffAt ℝ ∞ (fun z : E => (L z)†) 0 :=
    a.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contDiffAt.comp 0 L.contDiff.contDiffAt
  exact hb.add (hm.smul (ha.clm_comp L.contDiff.contDiffAt))

theorem met_smooth (hf : ContDiff ℝ ∞ f) (hp : Pole f)
    (hm : ContDiffAt ℝ ∞ μ 0) : ContDiffAt ℝ ∞ (met f μ L) 0 := by
  have h0 : (co f μ L 0).IsInvertible := by
    rw [co_zero]; exact ⟨ContinuousLinearEquiv.refl ℝ E,rfl⟩
  exact h0.contDiffAt_map_inverse.comp (0:E) (co_smooth L hf hp hm)

theorem entry_germ [FiniteDimensional ℝ E] (hf : ContDiff ℝ ∞ f) (hp : Pole f)
    (hμ : ∀ᶠ z in 𝓝 0, 0 ≤ μ z) (X Y : E) :
    entry f μ L X Y =ᶠ[𝓝 0] fun z => base f X Y z -
      μ z * ⟪L z (met f μ L z X), L z (op f z Y)⟫ := by
  filter_upwards [op_positive (E := E) hf hp,hμ] with z hz hm
  have h := co_inner L f μ z (met f μ L z X) (op f z Y)
  have hs : Symmetric (op f z) := op_symm f z
  rw [met,undo (co_positive L hz hm).inv,hs.inverse hz.inv,undo' hz.inv,
    ← op_symm,op_inner] at h
  change ⟪(co f μ L z).inverse X,Y⟫ = cart f z X Y -
    μ z * ⟪L z ((co f μ L z).inverse X), L z (op f z Y)⟫
  linarith only [h]

end Quotient
end Diameter.EndCheck
