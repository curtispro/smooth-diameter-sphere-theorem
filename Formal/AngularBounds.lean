import Formal.AngularFrame
import Formal.AngularContinuity

/-!
# Uniform angular bounds in all orthographic frames

The family is indexed by the entire compact set of orthonormal tangent
frames. No identification of derivatives across different frames is needed.
-/
noncomputable section
open Real Filter Topology Set Module
open scoped RealInnerProductSpace ContDiff
namespace Diameter.AngularProof
open MarkedDouble SliceChart PathConstants

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 350000
set_option maxRecDepth 4000

variable {E V W J : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup J] [NormedSpace ℝ J]
  {m : Mark E}

abbrev Space (E V : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] := SpherePath E × (V →L[ℝ] E)

def coords (z : Space E V) : Pair E V := (position z.1,z.2)
def center (z : Space E V) : ℝ × V := (z.1.1.val,0)

theorem coords_cont : Continuous (coords (E := E) (V := V)) :=
  (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).prodMk continuous_snd

theorem center_cont : Continuous (center (E := E) (V := V)) :=
  (continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prodMk continuous_const

def SmoothFrames (g : Angular m) (f : Pair E V → ℝ × V → J) : Prop :=
  ∀ z ∈ Frames g V, ContDiffAt ℝ ∞ (Function.uncurry f) (coords z,center z)

theorem SmoothFrames.values {g : Angular m} {f : Pair E V → ℝ × V → J} (hf : SmoothFrames g f) :
    ContinuousOn (fun z => f (coords z) (center z)) (Frames g V) := by
  intro z hz
  exact ((hf z hz).continuousAt.comp (x := z) (f := fun z : Space E V => (coords z,center z)) (coords_cont.prodMk center_cont).continuousAt).continuousWithinAt

theorem SmoothFrames.partial {g : Angular m} {f : Pair E V → ℝ × V → J} (hf : SmoothFrames g f) :
    ContinuousOn (fun z => fderiv ℝ (f (coords z)) (center z)) (Frames g V) := by
  intro z hz
  have hd := (smooth_partial (f := f) (hf z hz)).continuousAt
  exact (hd.comp (x := z) (f := fun z : Space E V => (coords z,center z)) (coords_cont.prodMk center_cont).continuousAt).continuousWithinAt

def spatial (C : Coeff V) (B : Endo V) (D : ℝ × V →L[ℝ] Endo V) : Coeff V :=
  D.comp (ContinuousLinearMap.inr ℝ ℝ V) +
    ((ContinuousLinearMap.compL ℝ V V V).flip B).comp C -
    (ContinuousLinearMap.compL ℝ V V V B).comp C

theorem spatial_apply (C : ℝ × V → Coeff V) (B : ℝ × V → Endo V) (q : ℝ × V) (X Y : V) :
    nabla C B q X Y = spatial (C q) (B q) (fderiv ℝ B q) X Y := rfl

theorem spatial_cont {g : Angular m} {C : Pair E V → ℝ × V → Coeff V}
    {B : Pair E V → ℝ × V → Endo V} (hc : SmoothFrames g C) (hb : SmoothFrames g B) :
    ContinuousOn (fun z => spatial (C (coords z) (center z)) (B (coords z) (center z))
      (fderiv ℝ (B (coords z)) (center z))) (Frames g V) := by
  have ha := hb.values
  have h₁ := hb.partial.clm_comp (continuousOn_const (c := ContinuousLinearMap.inr ℝ ℝ V))
  have h₂ := ((ContinuousLinearMap.compL ℝ V V V).flip.continuous).comp_continuousOn ha
  have h₃ := ((ContinuousLinearMap.compL ℝ V V V).continuous).comp_continuousOn ha
  exact (h₁.add (h₂.clm_comp hc.values)).sub (h₃.clm_comp hc.values)

private theorem bound_image {T U : Type} [TopologicalSpace T] [NormedAddCommGroup U]
    {s : Set T} {f : T → U} (hs : IsCompact s) (hf : ContinuousOn f s) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ x ∈ s, ‖f x‖ ≤ b := by
  obtain ⟨b,hb⟩ := hs.bddAbove_image hf.norm
  exact ⟨max 0 b,le_max_left _ _,fun x hx => le_max_of_le_right (hb ⟨x,hx,rfl⟩)⟩

def curvature (C : Pair E V → ℝ × V → Coeff V) (z : Space E V × V × V) : ℝ :=
  ⟪sliceCurvature (C (coords z.1)) (center z.1) z.2.1 z.2.2 z.2.2,z.2.1⟫

def tests (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] : Set (V × V) :=
  {z | Orthonormal ℝ ![z.1,z.2]}

theorem tests_compact (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] : IsCompact (tests V) := by
  have hc := isCompact_sphere (0:V) 1
  refine (hc.prod hc).of_isClosed_subset ?_ ?_
  · have hv (i : Fin 2) : Continuous (fun z : V × V => ![z.1,z.2] i) := by
      fin_cases i
      · exact continuous_fst
      · exact continuous_snd
    simp only [tests,orthonormal_iff_ite,setOf_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_eq ((hv i).inner (hv j)) continuous_const
  · intro z hz
    exact ⟨mem_sphere_zero_iff_norm.mpr (hz.1 0),mem_sphere_zero_iff_norm.mpr (hz.1 1)⟩

theorem curvature_cont {g : Angular m} {C : Pair E V → ℝ × V → Coeff V} (hc : SmoothFrames g C) :
    ContinuousOn (curvature C) (Frames g V ×ˢ tests V) := by
  have hx : ContinuousOn (fun z : Space E V × V × V => z.2.1) (Frames g V ×ˢ tests V) :=
    (continuous_fst.comp continuous_snd).continuousOn
  have hy : ContinuousOn (fun z : Space E V × V × V => z.2.2) (Frames g V ×ˢ tests V) :=
    (continuous_snd.comp continuous_snd).continuousOn
  have hp : MapsTo Prod.fst (Frames g V ×ˢ tests V) (Frames g V) := fun _ h => h.1
  have hC := hc.values.comp continuous_fst.continuousOn hp
  have hD := hc.partial.comp continuous_fst.continuousOn hp
  have hX := (hC.clm_apply hx)
  have hY := (hC.clm_apply hy)
  have dX := hD.clm_apply (continuousOn_const (c := (0:ℝ)) |>.prodMk hx)
  have dY := hD.clm_apply (continuousOn_const (c := (0:ℝ)) |>.prodMk hy)
  have h₁ := ((dX.clm_apply hy).clm_apply hy).add (hX.clm_apply (hY.clm_apply hy))
  have h₂ := ((dY.clm_apply hx).clm_apply hy).add (hY.clm_apply (hX.clm_apply hy))
  exact (h₁.sub h₂).inner hx

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]

theorem uniform_bounds (g : Angular m) {C : Pair E V → ℝ × V → Coeff V}
    {B : Pair E V → ℝ × V → Endo V} (hc : SmoothFrames g C) (hb : SmoothFrames g B)
    (hr : ∀ z ∈ Frames g V, Regular (H g (coords z)) (C (coords z)) (B (coords z)) (center z))
    (hp : ∀ z ∈ Frames g V ×ˢ tests V, 0 < curvature C z) :
    ∃ κ K : ℝ, 0 < κ ∧ 0 ≤ K ∧ ∀ z ∈ Frames g V,
      Band.Angular (H g (coords z)) (C (coords z)) (B (coords z)) 0 z.1.1.val κ K := by
  have hf := compact_frames g V
  have ht := hf.prod (tests_compact V)
  have hk : ∃ κ : ℝ, 0 < κ ∧ ∀ z ∈ Frames g V ×ˢ tests V, κ ≤ curvature C z := by
    by_cases hs : (Frames g V ×ˢ tests V).Nonempty
    · obtain ⟨z,hz,hm⟩ := ht.exists_isMinOn hs (curvature_cont hc)
      exact ⟨_,hp z hz,fun _ h => hm h⟩
    · exact ⟨1,one_pos,fun z hz => (hs ⟨z,hz⟩).elim⟩
  obtain ⟨κ,hκ,hq⟩ := hk
  obtain ⟨b,hb'⟩ := hf.bddAbove_image (hb.values.norm)
  obtain ⟨d,hd'⟩ := hf.bddAbove_image
    (hb.partial.clm_apply (continuousOn_const (c := ((1:ℝ),(0:V))))).norm
  obtain ⟨l,_,hl'⟩ := bound_image (U := Coeff V) hf (spatial_cont hc hb)
  refine ⟨κ,max 0 (max b (max d l)),hκ,le_max_left _ _,?_⟩
  intro z hz
  refine ⟨hr z hz,normal_H g (coords z) z.1.1.val hz.2,?_,?_,?_,?_⟩
  · intro X Y hXY
    exact hq (z,X,Y) ⟨hz,hXY⟩
  · exact le_max_of_le_right (le_max_of_le_left (hb' ⟨z,hz,rfl⟩))
  · have hd := (hr z hz).dS
    have he : deriv (fun t => B (coords z) (t,0)) z.1.1.val =
        fderiv ℝ (B (coords z)) (center z) (1,0) :=
      (hd.hasFDerivAt.comp_hasDerivAt z.1.1.val
        ((hasDerivAt_id' z.1.1.val).prodMk (hasDerivAt_const z.1.1.val (0:V)))).deriv
    rw [he]
    exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_left (hd' ⟨z,hz,rfl⟩)))
  · exact ⟨_,le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (hl' z hz))),
      spatial_apply _ _ _⟩

#print axioms uniform_bounds
end Diameter.AngularProof
