import Formal.CoveredPath
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Existence and compactness of all normalized angular frames

An individual orthonormal basis is chosen only on one tangent hyperplane.
The continuous estimates use the entire compact frame space.
-/

noncomputable section
open Real Filter Topology Set Module
open scoped RealInnerProductSpace ContDiff
namespace Diameter.AngularProof
open MarkedDouble PathConstants PathToDouble

variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {m : Mark E}

def Frames (g : Angular m) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    Set (SpherePath E × (V →L[ℝ] E)) :=
  {z | (∀ X, ⟪position z.1,z.2 X⟫ = 0) ∧ ∀ X Y, h g z.1 (z.2 X) (z.2 Y) = ⟪X,Y⟫}

theorem closed_frames (g : Angular m) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    IsClosed (Frames g V) := by
  have hn : Continuous (position (E := E)) := continuous_subtype_val.comp continuous_snd
  have hi (X : V) : Continuous (fun z : SpherePath E × (V →L[ℝ] E) => z.2 X) :=
    continuous_snd.clm_apply continuous_const
  unfold Frames
  simp only [setOf_and, setOf_forall]
  exact (isClosed_iInter (fun X => isClosed_eq ((hn.comp continuous_fst).inner (hi X))
    continuous_const)).inter (isClosed_iInter fun X => isClosed_iInter fun Y =>
      isClosed_eq ((((PathToDouble.continuous g).comp continuous_fst).clm_apply
        (hi X)).clm_apply (hi Y)) continuous_const)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]

theorem compact_frames (g : Angular m) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] : IsCompact (Frames g V) := by
  letI : CompactSpace ↥(Metric.sphere (0 : E) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hn : Continuous (position (E := E)) := continuous_subtype_val.comp continuous_snd
  have hf : PathConstants.Family position (h g) :=
    ⟨hn,PathToDouble.continuous g,PathToDouble.positive g⟩
  have hc := (compact_unit hf).image continuous_snd
  obtain ⟨r,hr⟩ := hc.bddAbove_image continuous_norm.continuousOn
  refine (isCompact_univ.prod (isCompact_closedBall (0 : V →L[ℝ] E) (max 0 r))).of_isClosed_subset
    (closed_frames g V) ?_
  intro z hz
  refine ⟨mem_univ _,mem_closedBall_zero_iff.mpr
    (ContinuousLinearMap.opNorm_le_of_unit_norm (le_max_left _ _) ?_)⟩
  intro X hX
  refine le_max_of_le_right (hr ⟨z.2 X,⟨(z.1,z.2 X),⟨hz.1 X,?_⟩,rfl⟩,rfl⟩)
  rw [hz.2,real_inner_self_eq_norm_sq,hX,one_pow]

private theorem isometric_basis {J : Type} [AddCommGroup J] [Module ℝ J] [FiniteDimensional ℝ J]
    (hJ : InnerProductSpace.Core ℝ J) (hd : finrank ℝ V = finrank ℝ J) :
    ∃ e : V ≃ₗ[ℝ] J, ∀ X Y, hJ.inner (e X) (e Y) = ⟪X,Y⟫ := by
  letI : InnerProductSpace.Core ℝ J := hJ
  letI : NormedAddCommGroup J := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
  letI := InnerProductSpace.ofCore hJ
  let e := (stdOrthonormalBasis ℝ V).equiv (stdOrthonormalBasis ℝ J) (finCongr hd)
  exact ⟨e.toLinearEquiv,e.inner_map_map⟩

theorem frame_exists (g : Angular m) (hd : finrank ℝ E = finrank ℝ V + 1) (p : SpherePath E) :
    ∃ i : V →L[ℝ] E, (p,i) ∈ Frames g V ∧ ∃ proj : E →L[ℝ] V,
      (∀ v, proj (i v) = v) ∧ proj (position p) = 0 ∧
      ∀ W, ⟪position p,W⟫ = 0 → i (proj W) = W := by
  let y := position p
  have hy : ‖y‖ = 1 := by simp [y,position]
  have hyy : ⟪y,y⟫ = 1 := by rw [real_inner_self_eq_norm_sq,hy,one_pow]
  let l : E →ₗ[ℝ] ℝ := (innerSL ℝ y).toLinearMap
  have ly : l y = 1 := hyy
  let J := LinearMap.ker l
  have hdim : finrank ℝ V = finrank ℝ J := by
    have hs : Function.Surjective l := fun a => ⟨a • y,by rw [map_smul,ly,smul_eq_mul,mul_one]⟩
    have he := LinearMap.finrank_range_add_finrank_ker l
    rw [LinearMap.range_eq_top.mpr hs,finrank_top,finrank_self,hd] at he
    rw [add_comm] at he
    exact (Nat.add_right_cancel he).symm
  have tj (x : J) : ⟪y,(x:E)⟫ = 0 := x.property
  have pos (x : J) (hx : x ≠ 0) : 0 < h g p x x :=
    g.positive _ _ _ hy (tj x) (fun he => hx (Subtype.ext he))
  let hJ : InnerProductSpace.Core ℝ J := {
    inner := fun x y => h g p x y
    conj_inner_symm := fun x y => by
      change (starRingEnd ℝ) (h g p y x) = h g p x y
      simpa using g.symmetric p.1.val _ _ _ hy (tj y) (tj x)
    re_inner_nonneg := fun x => by
      change 0 ≤ h g p x x
      by_cases hx : x = 0
      · simp [hx]
      · exact (pos x hx).le
    add_left := fun x y z => by
      change h g p ((x:E)+(y:E)) z = h g p x z + h g p y z
      rw [map_add, ContinuousLinearMap.add_apply]
    smul_left := fun x y a => by
      change h g p (a • (x:E)) y = (starRingEnd ℝ) a * h g p x y
      simp
    definite := fun x hx => by
      by_contra hn
      exact (pos x hn).ne' hx }
  obtain ⟨e,he⟩ := isometric_basis hJ hdim
  let i := LinearMap.toContinuousLinearMap (J.subtype.comp e.toLinearMap)
  let P : E →ₗ[ℝ] E := LinearMap.id - l.smulRight y
  have eq (W : E) : P W = W - l W • y := rfl
  let Q := P.codRestrict J (fun W => by
    change l (P W) = 0
    rw [eq,map_sub,map_smul,ly,smul_eq_mul,mul_one,sub_self])
  let proj := LinearMap.toContinuousLinearMap (e.symm.toLinearMap.comp Q)
  refine ⟨i,⟨fun X => tj (e X),he⟩,proj,?_,?_,?_⟩
  · intro v
    change e.symm (Q (e v)) = v
    have hq : Q (e v) = e v := by
      apply Subtype.ext
      change P (e v) = e v
      rw [eq,show l (e v) = 0 from (e v).property, zero_smul,sub_zero]
    rw [hq,e.symm_apply_apply]
  · change e.symm (Q y) = 0
    have hq : Q y = 0 := by
      apply Subtype.ext
      change P y = 0
      rw [eq,ly,one_smul,sub_self]
    rw [hq,map_zero]
  · intro W hw
    change (e (e.symm (Q W)) : E) = W
    rw [e.apply_symm_apply]
    change P W = W
    rw [eq,show l W = 0 from hw,zero_smul,sub_zero]

#print axioms compact_frames
#print axioms frame_exists
end Diameter.AngularProof
