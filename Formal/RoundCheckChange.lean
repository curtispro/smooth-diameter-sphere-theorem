import Formal.SliceChart
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Coordinate invariance of metric curvature

Work on germs in real normed spaces. A transition with invertible derivative
is used only on its domain. The pullback identity, torsion freeness and metric
compatibility imply the Christoffel transformation formula on a neighbourhood.
We differentiate that formula and cancel the third derivatives by Schwarz.
The four-slot numerator and the Gram quotient then agree in both coordinates.
-/

set_option maxHeartbeats 1000000
noncomputable section
open Filter Topology
open scoped ContDiff
namespace Diameter.Change
open SliceChart

variable {V W U : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup U]
  {g : V → Form V} {h : W → Form W} {C : V → Coeff V} {K : W → Coeff W}
  {x : V} {F : V → W}

/-- Local metric and connection equations in a coordinate system. -/
structure Compatible (g : V → Form V) (C : V → Coeff V) (x : V) : Prop where
  smooth : ∀ᶠ q in 𝓝 x, DifferentiableAt ℝ g q
  dC : DifferentiableAt ℝ C x
  symm : ∀ᶠ q in 𝓝 x, ∀ X Y, g q X Y = g q Y X
  torsion : ∀ᶠ q in 𝓝 x, ∀ X Y, C q X Y = C q Y X
  metric : ∀ᶠ q in 𝓝 x, ∀ A Y Z,
    fderiv ℝ g q A Y Z = g q (C q A Y) Z + g q Y (C q A Z)

def Riem (C : V → Coeff V) (x X Y Z : V) :=
  fderiv ℝ C x X Y Z + C x X (C x Y Z) -
  (fderiv ℝ C x Y X Z + C x Y (C x X Z))

def Sectional (g : V → Form V) (C : V → Coeff V) (x X Y : V) :=
  g x (Riem C x X Y Y) X / (g x X X * g x Y Y - (g x X Y)^2)

def Pull (g : V → Form V) (h : W → Form W) (F : V → W) (x : V) : Prop :=
  ∀ᶠ q in 𝓝 x, ∀ Y Z, g q Y Z = h (F q) (fderiv ℝ F q Y) (fderiv ℝ F q Z)

private lemma open_inverse [Nontrivial V] [CompleteSpace V]
    {A : U → V →L[ℝ] W} {p : U} (ha : ContinuousAt A p) (hi : (A p).IsInvertible) :
    ∀ᶠ q in 𝓝 p, (A q).IsInvertible := by
  have hc : ContinuousAt (fun q => (A q).inverse) p :=
    (hi.contDiffAt_map_inverse (n := ∞)).continuousAt.comp ha
  have hn : (A p).inverse ≠ 0 := by
    obtain ⟨v,hv⟩ := exists_ne (0:V)
    have he := (hi.inverse_apply_eq (x := v) (y := A p v)).mpr rfl
    intro hz
    rw [hz, ContinuousLinearMap.zero_apply] at he
    exact hv he.symm
  filter_upwards [hc.eventually (isOpen_ne.mem_nhds hn)] with q hq
  by_contra hq'
  exact hq (ContinuousLinearMap.inverse_of_not_isInvertible hq')

private theorem diff_pull (hG : DifferentiableAt ℝ g x) (hH : DifferentiableAt ℝ h (F x))
    (hf : ContDiffAt ℝ 2 F x) (he : Pull g h F x) (A Y Z : V) :
    fderiv ℝ g x A Y Z =
      h (F x) (fderiv ℝ F x Y) (fderiv ℝ (fderiv ℝ F) x A Z) +
      (h (F x) (fderiv ℝ (fderiv ℝ F) x A Y) (fderiv ℝ F x Z) +
       fderiv ℝ h (F x) (fderiv ℝ F x A) (fderiv ℝ F x Y) (fderiv ℝ F x Z)) := by
  have hg : HasFDerivAt g (fderiv ℝ g x) x := DifferentiableAt.hasFDerivAt (𝕜 := ℝ) (f := g) hG
  have hv := (hg.clm_apply (hasFDerivAt_const Y x (𝕜 := ℝ))).clm_apply
    (hasFDerivAt_const Z x (𝕜 := ℝ))
  have hdF := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl
  have hq (T : V) := hdF.hasFDerivAt.clm_apply (hasFDerivAt_const T x (𝕜 := ℝ))
  have hh := (DifferentiableAt.hasFDerivAt (𝕜 := ℝ) (f := h) hH).comp (g := h) (f := F) x (hf.differentiableAt one_le_two).hasFDerivAt
  have hw := (hh.clm_apply (hq Y)).clm_apply (hq Z)
  have eq : (fun q => g q Y Z) =ᶠ[𝓝 x] (fun q =>
      h (F q) (fderiv ℝ F q Y) (fderiv ℝ F q Z)) := he.mono fun _ heq => heq Y Z
  have e := congrArg (fun D : V →L[ℝ] ℝ => D A) eq.fderiv_eq
  simp only [Function.comp_def] at hw
  rw [hv.fderiv,hw.fderiv] at e
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.zero_apply,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.flip_apply, map_zero,zero_add] using e

def deviation (F : V → W) (C : V → Coeff V) (K : W → Coeff W) (x X Y : V) :=
  fderiv ℝ F x (C x X Y) - fderiv ℝ (fderiv ℝ F) x X Y -
    K (F x) (fderiv ℝ F x X) (fderiv ℝ F x Y)

/-- The deviation paired with a third argument is antisymmetric in the
last two slots. Symmetry in the first two will force it to vanish. -/
private theorem skew (hG : Compatible g C x) (hH : Compatible h K (F x))
    (hf : ContDiffAt ℝ 2 F x) (he : Pull g h F x) :
    ∀ᶠ q in 𝓝 x, ∀ A Y Z, h (F q) (deviation F C K q A Y) (fderiv ℝ F q Z) +
      h (F q) (deviation F C K q A Z) (fderiv ℝ F q Y) = 0 := by
  unfold Pull at he
  have hc := hf.continuousAt
  filter_upwards [hf.eventually (by simp),hG.smooth,hG.metric,hc.eventually hH.smooth,
    hc.eventually hH.metric,hc.eventually hH.symm,he,he.eventually_nhds]
    with q hf' hg hm hh hn hs heq hep A Y Z
  have hd := diff_pull hg hh hf' hep A Y Z
  rw [hm,heq,heq,hn] at hd
  simp only [deviation,map_sub,ContinuousLinearMap.sub_apply]
  rw [hs (fderiv ℝ F q Y),hs (fderiv ℝ F q Y),hs (fderiv ℝ F q Y)] at hd
  linarith only [hd]

variable [Nontrivial V] [Nontrivial W] [CompleteSpace V] [CompleteSpace W]

theorem transform (hG : Compatible g C x) (hH : Compatible h K (F x))
    (hf : ContDiffAt ℝ 2 F x) (he : Pull g h F x)
    (hh : (h (F x)).IsInvertible) (hi : (fderiv ℝ F x).IsInvertible) :
    ∀ᶠ q in 𝓝 x, ∀ A Y, fderiv ℝ F q (C q A Y) =
      fderiv ℝ (fderiv ℝ F) q A Y + K (F q) (fderiv ℝ F q A) (fderiv ℝ F q Y) := by
  have hc := hf.continuousAt
  have hh' := open_inverse (hH.smooth.self_of_nhds.continuousAt) hh
  have hi' := open_inverse ((hf.fderiv_right (m := 1) (by norm_num)).continuousAt) hi
  filter_upwards [skew hG hH hf he,hG.torsion,hc.eventually hH.torsion,
    hc.eventually hh',hi',hf.eventually (by simp)] with q hs ht hu hv hw hq A Y
  have symm (X Y : V) : deviation F C K q X Y = deviation F C K q Y X := by
    unfold deviation
    rw [ht,hu,(hq.isSymmSndFDerivAt (by simp)).eq X Y]
  have hhj : Function.Injective (h (F q)) := by
    obtain ⟨e,heq⟩ := hv
    rw [← heq]
    exact e.injective
  have hfs : Function.Surjective (fderiv ℝ F q) := by
    obtain ⟨e,heq⟩ := hw
    rw [← heq]
    exact e.surjective
  have hz : deviation F C K q A Y = 0 := by
    apply hhj
    ext Z
    obtain ⟨W,rfl⟩ := hfs Z
    rw [map_zero,ContinuousLinearMap.zero_apply]
    have h₁ := hs A Y W
    have h₂ := hs Y A W
    have h₃ := hs W A Y
    rw [symm Y A] at h₂
    rw [symm W A,symm W Y] at h₃
    linarith only [h₁,h₂,h₃]
  unfold deviation at hz
  rw [sub_eq_zero,sub_eq_iff_eq_add,add_comm] at hz
  exact hz

omit [Nontrivial V] [Nontrivial W] [CompleteSpace V] [CompleteSpace W] in
private theorem diff_transform (hc : DifferentiableAt ℝ C x)
    (hk : DifferentiableAt ℝ K (F x)) (hf : ContDiffAt ℝ ∞ F x)
    (ht : ∀ᶠ q in 𝓝 x, ∀ A Y, fderiv ℝ F q (C q A Y) =
      fderiv ℝ (fderiv ℝ F) q A Y + K (F q) (fderiv ℝ F q A) (fderiv ℝ F q Y))
    (X Y Z : V) :
    fderiv ℝ F x (fderiv ℝ C x X Y Z) + fderiv ℝ (fderiv ℝ F) x X (C x Y Z) =
      fderiv ℝ (fderiv ℝ (fderiv ℝ F)) x X Y Z +
        (K (F x) (fderiv ℝ F x Y) (fderiv ℝ (fderiv ℝ F) x X Z) +
          (K (F x) (fderiv ℝ (fderiv ℝ F) x X Y) (fderiv ℝ F x Z) +
           fderiv ℝ K (F x) (fderiv ℝ F x X) (fderiv ℝ F x Y) (fderiv ℝ F x Z))) := by
  have hd := hf.fderiv_right (m := 2) (WithTop.coe_le_coe.mpr (le_top : (3 : ℕ∞) ≤ ⊤))
  have hdF := (hd.differentiableAt one_le_two).hasFDerivAt
  have hd2 := ((hd.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl).hasFDerivAt
  have hy := hasFDerivAt_const Y x (𝕜 := ℝ)
  have hz := hasFDerivAt_const Z x (𝕜 := ℝ)
  have hc₁ : HasFDerivAt C (fderiv ℝ C x) x := DifferentiableAt.hasFDerivAt (𝕜 := ℝ) (f := C) hc
  have hv := hdF.clm_apply ((hc₁.clm_apply hy).clm_apply hz)
  have hk' := (DifferentiableAt.hasFDerivAt (𝕜 := ℝ) (f := K) hk).comp (g := K) (f := F) x (hf.differentiableAt (by simp)).hasFDerivAt
  have hw := ((hd2.clm_apply hy).clm_apply hz).fun_add
    ((hk'.clm_apply (hdF.clm_apply hy)).clm_apply (hdF.clm_apply hz))
  have eq : (fun q => fderiv ℝ F q (C q Y Z)) =ᶠ[𝓝 x] (fun q =>
      fderiv ℝ (fderiv ℝ F) q Y Z + K (F q) (fderiv ℝ F q Y) (fderiv ℝ F q Z)) :=
    ht.mono fun _ heq => heq Y Z
  have e := congrArg (fun D : V →L[ℝ] W => D X) eq.fderiv_eq
  simp only [Function.comp_def] at hw
  rw [hv.fderiv,hw.fderiv] at e
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.zero_apply,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.flip_apply, map_zero,zero_add] using e

/-- The full three-input, one-output curvature tensor is natural under any
smooth change of coordinates with invertible differential at the point. -/
theorem riemann (hG : Compatible g C x) (hH : Compatible h K (F x))
    (hf : ContDiffAt ℝ ∞ F x) (he : Pull g h F x)
    (hh : (h (F x)).IsInvertible) (hi : (fderiv ℝ F x).IsInvertible) (X Y Z : V) :
    fderiv ℝ F x (Riem C x X Y Z) =
      Riem K (F x) (fderiv ℝ F x X) (fderiv ℝ F x Y) (fderiv ℝ F x Z) := by
  have hf2 := hf.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  have ht := transform hG hH hf2 he hh hi
  have ht₀ := ht.self_of_nhds
  have hd (U V : V) := diff_transform hG.dC hH.dC hf ht U V Z
  have hs := (hf2.isSymmSndFDerivAt (by simp)).eq X Y
  have hs' := ((hf.fderiv_right (m := 2) (WithTop.coe_le_coe.mpr
    (le_top : (3 : ℕ∞) ≤ ⊤))).isSymmSndFDerivAt (by simp)).eq X Y
  unfold Riem
  rw [map_sub,map_add,map_add,ht₀ X (C x Y Z),ht₀ Y (C x X Z),ht₀ Y Z,ht₀ X Z,
    ← add_assoc, hd X Y, ← add_assoc _ (fderiv ℝ (fderiv ℝ F) x Y (C x X Z)),
    hd Y X, hs,hs',map_add,map_add]
  abel

theorem sectional (hG : Compatible g C x) (hH : Compatible h K (F x))
    (hf : ContDiffAt ℝ ∞ F x) (he : Pull g h F x)
    (hh : (h (F x)).IsInvertible) (hi : (fderiv ℝ F x).IsInvertible) (X Y : V) :
    Sectional g C x X Y = Sectional h K (F x) (fderiv ℝ F x X) (fderiv ℝ F x Y) := by
  unfold Sectional
  simp only [he.self_of_nhds,riemann hG hH hf he hh hi]

section Slice
variable {H : ℝ × V → Form V} {A : ℝ × V → Coeff V}
    {B : ℝ × V → Endo V} {t : ℝ}

omit [Nontrivial W] [CompleteSpace W] [Nontrivial V] [CompleteSpace V] in
private theorem fixed_deriv {P : ℝ × V → W} (hp : DifferentiableAt ℝ P (t,x))
    (X : V) : fderiv ℝ (fun z => P (t,z)) x X = fderiv ℝ P (t,x) (0,X) := by
  have hs := (hasFDerivAt_const t x (𝕜 := ℝ)).prodMk (hasFDerivAt_id (𝕜 := ℝ) x)
  have h₀ := hp.hasFDerivAt.comp (f := fun q : V => (t,q)) (g := P) x hs
  simp only [Function.comp_def] at h₀
  rw [h₀.fderiv]
  rfl

omit [Nontrivial V] [CompleteSpace V] in
theorem slice_compatible (hr : Regular H A B (t,x)) :
    Compatible (fun z => H (t,z)) (fun z => A (t,z)) x := by
  have h₀ : Differentiable ℝ (fun z : V => (t,z)) := by fun_prop
  have hc := (h₀ x).continuousAt
  have hd := hc.eventually (hr.smooth.eventually (by simp))
  refine ⟨?_,hr.dC.comp (g := A) x (h₀ x),hc.eventually hr.symm,hc.eventually hr.torsion,?_⟩
  · filter_upwards [hd] with z hz
    exact (hz.differentiableAt one_le_two).comp (g := H) z (h₀ z)
  · filter_upwards [hd,hc.eventually hr.spatial] with z hz hs X Y Z
    rw [fixed_deriv (P := H) (W := Form V) (hz.differentiableAt one_le_two),hs]

omit [Nontrivial V] [CompleteSpace V] in
theorem slice_riem (hr : Regular H A B (t,x)) (X Y Z : V) :
    Riem (fun z => A (t,z)) x X Y Z = sliceCurvature A (t,x) X Y Z := by
  simp only [Riem,sliceCurvature,fixed_deriv (P := A) (W := Coeff V) hr.dC]
end Slice

#print axioms riemann
#print axioms sectional
#print axioms slice_compatible
#print axioms slice_riem
end Diameter.Change
