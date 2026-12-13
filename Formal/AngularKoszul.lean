import Formal.CoveredPath
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# The angular connection from an actual metric in a sphere chart

The two coefficients below are defined from the first Fréchet derivative
of the metric by raising the last index. No connection or compatibility
data enter the definition of positive curvature.
-/
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4000
noncomputable section
open Real Filter Topology Set Module
open scoped RealInnerProductSpace ContDiff
namespace Diameter.AngularProof
open MarkedDouble SliceChart

variable {E V W : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {m : Mark E} {g : Angular m}

abbrev Hom (A B : Type) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] := A →L[ℝ] B

abbrev Jet (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  Hom (ℝ × V) (Form V)

open ContinuousLinearMap in
def firstKind (D : Jet V) : Hom V (Form V) :=
  let A := D.comp (inr ℝ ℝ V)
  (1/2:ℝ) • (A + A.flip - (flipₗᵢ ℝ V V ℝ).toContinuousLinearEquiv.toContinuousLinearMap.comp A.flip)

def koszul (H : Form V) (D : Jet V) : Coeff V :=
  (ContinuousLinearMap.compL ℝ V (V →L[ℝ] ℝ) V H.inverse).comp (firstKind D)

def raisedTime (H : Form V) (D : Jet V) : Endo V :=
  H.inverse.comp ((1/2:ℝ) • D (1,0))

def christoffel (H : ℝ × V → Form V) (q : ℝ × V) : Coeff V :=
  koszul (H q) (fderiv ℝ H q)

def second (H : ℝ × V → Form V) (q : ℝ × V) : Endo V :=
  raisedTime (H q) (fderiv ℝ H q)

/-- Positive curvature on all orthonormal pairs in normalized orthographic charts. -/
def Positive (g : Angular m) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] : Prop :=
  ∀ p : PathConstants.SpherePath E, ∀ i : V →L[ℝ] E,
    (∀ X, ⟪PathConstants.position p,i X⟫ = 0) →
    (∀ X Y, PathToDouble.h g p (i X) (i Y) = ⟪X,Y⟫) →
    ∀ X Y : V, Orthonormal ℝ ![X,Y] →
    0 < ⟪sliceCurvature (christoffel (CoveredPath.angular g (PathConstants.position p) i))
      (p.1.val,0) X Y Y,X⟫

theorem firstKind_apply (D : Jet V) (X Y Z : V) :
    firstKind D X Y Z = (1/2:ℝ) * (D (0,X) Y Z + D (0,Y) X Z - D (0,Z) X Y) := rfl

theorem koszul_apply (H : Form V) (D : Jet V) (X Y : V) :
    koszul H D X Y = H.inverse (firstKind D X Y) := rfl

theorem second_apply (H : Form V) (D : Jet V) (X : V) :
    raisedTime H D X = H.inverse (((1/2:ℝ) • D (1,0)) X) := rfl

private theorem smooth_post {U J : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ U]
    (T : U →ₗ[ℝ] J) {D : W → U} {p : W} (hd : ContDiffAt ℝ ∞ D p) :
    ContDiffAt ℝ ∞ (fun q => T (D q)) p :=
  (LinearMap.toContinuousLinearMap T).contDiff.contDiffAt.comp p hd

theorem firstKind_smooth [FiniteDimensional ℝ V] {D : W → Jet V} {p : W} (hd : ContDiffAt ℝ ∞ D p) :
    ContDiffAt ℝ ∞ (fun q => firstKind (D q)) p := by
  let T : Jet V →ₗ[ℝ] Hom V (Form V) := {
    toFun := firstKind
    map_add' := by
      intro x y
      ext X Y Z
      simp only [firstKind_apply,ContinuousLinearMap.add_apply]
      ring
    map_smul' := by
      intro r x
      ext X Y Z
      simp only [firstKind_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,RingHom.id_apply]
      ring }
  exact smooth_post (U := Jet V) (J := Hom V (Form V)) T hd

theorem inverse_at_normal [CompleteSpace V] {H : Form V} (hn : ∀ X Y, H X Y = ⟪X,Y⟫) :
    H.IsInvertible := by
  refine ⟨(InnerProductSpace.toDual ℝ V).toContinuousLinearEquiv,?_⟩
  ext X Y
  exact (hn X Y).symm

variable [FiniteDimensional ℝ V]

theorem koszul_smooth {H : W → Form V} {D : W → Jet V} {p : W}
    (hh : ContDiffAt ℝ ∞ H p) (hd : ContDiffAt ℝ ∞ D p) (hi : (H p).IsInvertible) :
    ContDiffAt ℝ ∞ (fun q => koszul (H q) (D q)) p := by
  have ha := (hi.contDiffAt_map_inverse (n := ∞)).comp p hh
  exact (contDiffAt_const.clm_apply ha).clm_comp (firstKind_smooth hd)

theorem raisedTime_smooth {H : W → Form V} {D : W → Jet V} {p : W}
    (hh : ContDiffAt ℝ ∞ H p) (hd : ContDiffAt ℝ ∞ D p) (hi : (H p).IsInvertible) :
    ContDiffAt ℝ ∞ (fun q => raisedTime (H q) (D q)) p := by
  have ha := (hi.contDiffAt_map_inverse (n := ∞)).comp p hh
  exact ha.clm_comp (contDiffAt_const.smul (hd.clm_apply contDiffAt_const))

theorem invertible_near [Nontrivial V] {H : W → Form V} {p : W}
    (hh : ContDiffAt ℝ ∞ H p) (hi : (H p).IsInvertible) :
    ∀ᶠ q in 𝓝 p, (H q).IsInvertible := by
  have hc := ((hi.contDiffAt_map_inverse (n := ∞)).comp p hh).continuousAt
  have hn : (H p).inverse ≠ 0 := by
    obtain ⟨v,hv⟩ := exists_ne (0:V)
    have he := (hi.inverse_apply_eq (x := v) (y := H p v)).mpr rfl
    intro hz
    rw [hz, ContinuousLinearMap.zero_apply] at he
    exact hv he.symm
  filter_upwards [hc.eventually (isOpen_ne.mem_nhds hn)] with q hq
  by_contra h
  exact hq (ContinuousLinearMap.inverse_of_not_isInvertible h)

variable {H : ℝ × V → Form V} {p : ℝ × V}

omit [FiniteDimensional ℝ V] in
theorem symmetric_diff (hh : ContDiffAt ℝ 1 H p)
    (hs : ∀ᶠ q in 𝓝 p, ∀ X Y, H q X Y = H q Y X) (X Y : V) (U : ℝ × V) :
    fderiv ℝ H p U X Y = fderiv ℝ H p U Y X := by
  have hG := (hh.differentiableAt le_rfl).hasFDerivAt
  have hd (A B : V) := (HasFDerivAt.clm_apply (𝕜 := ℝ) hG (hasFDerivAt_const A p (𝕜 := ℝ))).clm_apply
    (hasFDerivAt_const B p (𝕜 := ℝ))
  have he : (fun q => H q X Y) =ᶠ[𝓝 p] (fun q => H q Y X) :=
    hs.mono fun _ h => h X Y
  have ht := congrArg (fun T : (ℝ × V) →L[ℝ] ℝ => T U) he.fderiv_eq
  rw [(hd X Y).fderiv, (hd Y X).fderiv] at ht
  simpa only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.zero_apply, map_zero, zero_add] using ht

theorem regular [Nontrivial V] (hh : ContDiffAt ℝ ∞ H p)
    (hs : ∀ᶠ q in 𝓝 p, ∀ X Y, H q X Y = H q Y X)
    (hn : ∀ X Y, H p X Y = ⟪X,Y⟫) :
    Regular H (christoffel H) (second H) p := by
  have hi := inverse_at_normal hn
  have hf := hh.fderiv_right (m := ∞) (by simp)
  have hd := (hh.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)
  have ha := invertible_near hh hi
  have hsym : ∀ᶠ q in 𝓝 p, ∀ᶠ q' in 𝓝 q, ∀ X Y, H q' X Y = H q' Y X :=
    eventually_eventually_nhds.mpr hs
  refine ⟨hh.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)),
    (koszul_smooth hh hf hi).differentiableAt (by simp),
    (raisedTime_smooth hh hf hi).differentiableAt (by simp),?_,hs,?_,?_,?_⟩
  · intro X hX
    rw [hn,real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hX)
  · filter_upwards [hd,hsym] with q hd' hs' X Y
    rw [christoffel,koszul_apply,koszul_apply]
    congr 1
    ext Z
    rw [firstKind_apply,firstKind_apply,
      symmetric_diff hd' hs' X Y (0,Z),add_comm]
  · filter_upwards [hd,hsym,ha,hs] with q hd' hs' ha' he X Y Z
    have hl (U V W : _) : H q (christoffel H q U V) W = firstKind (fderiv ℝ H q) U V W := by
      rw [christoffel,koszul_apply]
      exact DFunLike.congr_fun (ha'.inverse_apply_eq.mp rfl).symm W
    rw [he Y,hl,hl,firstKind_apply,firstKind_apply,
      symmetric_diff hd' hs' Z Y (0,X)]
    ring
  · filter_upwards [ha] with q ha' X Y
    have hl : H q (second H q X) Y = ((1/2:ℝ) • fderiv ℝ H q (1,0)) X Y := by
      rw [second,second_apply]
      exact DFunLike.congr_fun (ha'.inverse_apply_eq.mp rfl).symm Y
    rw [hl,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
    ring

#print axioms regular
end Diameter.AngularProof
