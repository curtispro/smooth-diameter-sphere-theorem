import Formal.CoveredPath
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Curvature at the two marked endpoints

We work with a general smooth unit-valued parametrization into a Euclidean
space of codimension one. The metric need only equal the pullback at a
single fixed parameter. Torsion freeness and metricity determine the
tangential projection of its second derivative. Differentiating that
identity gives the Gauss equation, including on the pulled-back end.
-/

noncomputable section
open Real Filter Topology Set Module
open scoped RealInnerProductSpace ContDiff
namespace Diameter.RoundCheck
open MarkedDouble PathConstants CoveredPath SliceChart

variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {F : V → E} {u : ℝ} {x : V} {H : ℝ × V → SliceChart.Form V}
  {C : ℝ × V → Coeff V} {B : ℝ × V → Endo V}

private theorem normal_aux [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]
    (hd : finrank ℝ E = finrank ℝ V + 1)
    (D : V →L[ℝ] E) (n : E) (hn : ‖n‖ = 1)
    (ht : ∀ A, ⟪n,D A⟫ = 0) (hi : ∀ A B, ⟪D A,D B⟫ = ⟪A,B⟫)
    (W : E) (hw : ∀ A, ⟪W,D A⟫ = 0) : W = ⟪n,W⟫ • n := by
  let J : ℝ × V →ₗ[ℝ] E := {
    toFun := fun z => z.1 • n + D z.2
    map_add' := by intro a b; simp [add_smul]; abel
    map_smul' := by intro a b; simp [mul_smul, smul_add] }
  have hJ (z : ℝ × V) : ⟪n,J z⟫ = z.1 := by
    change ⟪n,z.1 • n + D z.2⟫ = z.1
    rw [inner_add_right, real_inner_smul_right, ht, real_inner_self_eq_norm_sq, hn]
    ring
  have hinj : Function.Injective J := by
    intro a b hab
    have h := congrArg (fun q => ⟪n,q⟫) hab
    change ⟪n,J a⟫ = ⟪n,J b⟫ at h
    rw [hJ,hJ] at h
    have h' : D a.2 = D b.2 := by
      change a.1 • n + D a.2 = b.1 • n + D b.2 at hab
      rw [h] at hab
      exact add_left_cancel hab
    refine Prod.ext h (sub_eq_zero.mp ?_)
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [← hi, map_sub, h', sub_self, inner_zero_left]
  have hr : finrank ℝ (ℝ × V) = finrank ℝ E := by
    rw [finrank_prod, finrank_self, hd, add_comm]
  obtain ⟨⟨a,b⟩,hz⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hr).mp hinj W
  rw [← hz, hJ]
  have hb := hw b
  change a • n + D b = a • n
  rw [← hz] at hb
  change ⟪a • n + D b,D b⟫ = 0 at hb
  rw [inner_add_left, real_inner_smul_left, ht, mul_zero, zero_add] at hb
  rw [inner_self_eq_zero.mp hb, add_zero]

/-- Unit sphere constraint differentiated once, on a germ. -/
theorem tangent (hf : DifferentiableAt ℝ F x) (hh : ∀ᶠ q in 𝓝 x, ‖F q‖ = 1)
    (A : V) : ⟪F x,fderiv ℝ F x A⟫ = 0 := by
  have he : (fun q => ⟪F q,F q⟫) =ᶠ[𝓝 x] (fun _ => (1:ℝ)) :=
    hh.mono fun q h => by simp only [real_inner_self_eq_norm_sq, h, one_pow]
  have h := congrArg (fun D : V →L[ℝ] ℝ => D A) he.fderiv_eq
  rw [(hf.hasFDerivAt.inner ℝ hf.hasFDerivAt).fderiv,fderiv_const_apply] at h
  simp only [ContinuousLinearMap.comp_apply, fderivInnerCLM_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.zero_apply] at h
  linarith [real_inner_comm (F x) (fderiv ℝ F x A)]

/-- Unit sphere constraint differentiated twice. -/
theorem normal (hf : ContDiffAt ℝ 2 F x) (hh : ∀ᶠ q in 𝓝 x, ‖F q‖ = 1)
    (A Z : V) : ⟪F x,fderiv ℝ (fderiv ℝ F) x A Z⟫ = -⟪fderiv ℝ F x A,fderiv ℝ F x Z⟫ := by
  have he : (fun q => ⟪F q,fderiv ℝ F q Z⟫) =ᶠ[𝓝 x] (fun _ => (0:ℝ)) := by
    filter_upwards [hh.eventually_nhds, hf.eventually (by simp)] with q h hq
    exact tangent (hq.differentiableAt one_le_two) h Z
  have hd := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl
  have hq := hd.hasFDerivAt.clm_apply (hasFDerivAt_const Z x (𝕜 := ℝ))
  have h := congrArg (fun D : V →L[ℝ] ℝ => D A) he.fderiv_eq
  rw [((hf.differentiableAt one_le_two).hasFDerivAt.inner ℝ hq).fderiv,fderiv_const_apply] at h
  simp only [ContinuousLinearMap.comp_apply, fderivInnerCLM_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.zero_apply,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.flip_apply, map_zero,zero_add] at h
  linarith

/-- The pullback identity is required only in space at the selected time. -/
def Pull (H : ℝ × V → SliceChart.Form V) (u : ℝ) (F : V → E) (x : V) : Prop :=
  ∀ᶠ q in 𝓝 x, ∀ Y Z, H (u,q) Y Z = ⟪fderiv ℝ F q Y,fderiv ℝ F q Z⟫

private theorem diff_pull (hd : DifferentiableAt ℝ H (u,x))
    (hf : ContDiffAt ℝ 2 F x) (he : Pull H u F x) (A Y Z : V) :
    fderiv ℝ H (u,x) (0,A) Y Z =
    ⟪fderiv ℝ F x Y,fderiv ℝ (fderiv ℝ F) x A Z⟫ +
    ⟪fderiv ℝ (fderiv ℝ F) x A Y,fderiv ℝ F x Z⟫ := by
  have hs := (hasFDerivAt_const u x (𝕜 := ℝ)).prodMk (hasFDerivAt_id (𝕜 := ℝ) x)
  have h0 := hd.hasFDerivAt.comp (f := fun q : V => (u,q)) (g := H) x hs
  have hv := (h0.clm_apply (hasFDerivAt_const Y x (𝕜 := ℝ))).clm_apply
    (hasFDerivAt_const Z x (𝕜 := ℝ))
  have hdF := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl
  have hq (T : V) := hdF.hasFDerivAt.clm_apply (hasFDerivAt_const T x (𝕜 := ℝ))
  have h : (fun q => H (u,q) Y Z) =ᶠ[𝓝 x] (fun q => ⟪fderiv ℝ F q Y,fderiv ℝ F q Z⟫) :=
    he.mono fun q hq => hq Y Z
  have h' := congrArg (fun D : V →L[ℝ] ℝ => D A) h.fderiv_eq
  simp only [Function.comp_def] at hv
  rw [hv.fderiv, ((hq Y).inner ℝ (hq Z)).fderiv] at h'
  simpa only [ContinuousLinearMap.comp_apply, fderivInnerCLM_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.zero_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.flip_apply, map_zero,zero_add] using h'

/-- The Christoffel term is the tangential projection of the second derivative. -/
private theorem projection (hr : Regular H C B (u,x)) (hf : ContDiffAt ℝ 2 F x)
    (he : Pull H u F x) :
    ∀ᶠ q in 𝓝 x, ∀ Y Z W,
    ⟪fderiv ℝ F q (C (u,q) Y Z),fderiv ℝ F q W⟫ =
    ⟪fderiv ℝ (fderiv ℝ F) q Y Z,fderiv ℝ F q W⟫ := by
  have ht : ContinuousAt (fun q : V => (u,q)) x := continuousAt_const.prodMk continuousAt_id
  unfold Pull at he
  filter_upwards [ht.eventually hr.spatial,ht.eventually hr.torsion,ht.eventually hr.symm,
    ht.eventually (hr.smooth.eventually (by simp)),hf.eventually (by simp),he,he.eventually_nhds]
    with q hs hτ hsym hd hq heq hep
  intro Y Z W
  have h (A U T : V) :=
    (diff_pull (hd.differentiableAt one_le_two) hq hep A U T).symm.trans (hs A U T)
  have h₁ := h Y Z W
  have h₂ := h Z Y W
  have h₃ := h W Y Z
  have hswap := (hq.isSymmSndFDerivAt (by simp)).eq
  rw [← heq]
  rw [hsym Z (C (u,q) Y W)] at h₁
  rw [hτ Z Y,hsym Y (C (u,q) Z W),hswap Z Y] at h₂
  rw [hτ W Y,hτ W Z,hsym Y (C (u,q) Z W),hswap W Y,hswap W Z,
    real_inner_comm (fderiv ℝ F q Z) (fderiv ℝ (fderiv ℝ F) q Y W)] at h₃
  linarith only [h₁,h₂,h₃]

/-- Differentiate the tangential projection identity before alternating. -/
private theorem projection_deriv (hr : Regular H C B (u,x)) (hf : ContDiffAt ℝ ∞ F x)
    (he : Pull H u F x) (A Y Z W : V) :
    ⟪fderiv ℝ F x (C (u,x) Y Z) - fderiv ℝ (fderiv ℝ F) x Y Z,
      fderiv ℝ (fderiv ℝ F) x A W⟫ +
    ⟪fderiv ℝ F x (fderiv ℝ C (u,x) (0,A) Y Z) +
      fderiv ℝ (fderiv ℝ F) x A (C (u,x) Y Z) -
      fderiv ℝ (fderiv ℝ (fderiv ℝ F)) x A Y Z,
      fderiv ℝ F x W⟫ = 0 := by
  have hf2 := hf.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  have hg : (fun q => ⟪fderiv ℝ F q (C (u,q) Y Z) - fderiv ℝ (fderiv ℝ F) q Y Z,
      fderiv ℝ F q W⟫) =ᶠ[𝓝 x] (fun _ => (0:ℝ)) := by
    filter_upwards [projection hr hf2 he] with q hq
    simp only [inner_sub_left, hq Y Z W, sub_self]
  have hs := (hasFDerivAt_const u x (𝕜 := ℝ)).prodMk (hasFDerivAt_id (𝕜 := ℝ) x)
  have h0 := hr.dC.hasFDerivAt.comp (f := fun q : V => (u,q)) (g := C) x hs
  have hv := (h0.clm_apply
    (hasFDerivAt_const Y x (𝕜 := ℝ))).clm_apply (hasFDerivAt_const Z x (𝕜 := ℝ))
  have hd := hf.fderiv_right (m := 2) (WithTop.coe_le_coe.mpr (le_top : (3 : ℕ∞) ≤ ⊤))
  have hdF := (hd.differentiableAt one_le_two).hasFDerivAt
  have hd2 := ((hd.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl).hasFDerivAt
  have hv₂ := (hd2.clm_apply (hasFDerivAt_const Y x (𝕜 := ℝ))).clm_apply
    (hasFDerivAt_const Z x (𝕜 := ℝ))
  have hv₃ := ((hdF.clm_apply hv).fun_sub hv₂).inner ℝ (hdF.clm_apply
    (hasFDerivAt_const W x (𝕜 := ℝ)))
  have h := congrArg (fun D : V →L[ℝ] ℝ => D A) hg.fderiv_eq
  simp only [Function.comp_def] at hv₃
  rw [hv₃.fderiv, fderiv_const_apply] at h
  simpa only [ContinuousLinearMap.comp_apply, fderivInnerCLM_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.zero_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.flip_apply,
    map_zero,zero_add] using h

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]

/-- At the centre the normal discrepancy is exactly the metric times F. -/
private theorem discrepancy (hd : finrank ℝ E = finrank ℝ V + 1)
    (hr : Regular H C B (u,x)) (hf : ContDiffAt ℝ 2 F x)
    (hh : ∀ᶠ q in 𝓝 x, ‖F q‖ = 1)
    (he : Pull H u F x) (hn : ∀ X Y, H (u,x) X Y = ⟪X,Y⟫) (Y Z : V) :
    fderiv ℝ F x (C (u,x) Y Z) - fderiv ℝ (fderiv ℝ F) x Y Z = ⟪Y,Z⟫ • F x := by
  have ht := tangent (hf.differentiableAt one_le_two) hh
  have hi (A W : V) := (he.self_of_nhds A W).symm.trans (hn A W)
  have hw (W : V) : ⟪fderiv ℝ F x (C (u,x) Y Z) - fderiv ℝ (fderiv ℝ F) x Y Z,
      fderiv ℝ F x W⟫ = 0 := by
    rw [inner_sub_left,(projection hr hf he).self_of_nhds Y Z W,sub_self]
  rw [normal_aux hd _ _ hh.self_of_nhds ht hi _ hw, inner_sub_right, ht,
    normal hf hh, hi, zero_sub, neg_neg]

/-- Gauss equation at an orthonormal centre, with the full four-slot tensor. -/
theorem round (hd : finrank ℝ E = finrank ℝ V + 1)
    (hr : Regular H C B (u,x)) (hf : ContDiffAt ℝ ∞ F x)
    (hh : ∀ᶠ q in 𝓝 x, ‖F q‖ = 1)
    (he : Pull H u F x) (hn : ∀ X Y, H (u,x) X Y = ⟪X,Y⟫) (X Y Z W : V) :
    ⟪sliceCurvature C (u,x) X Y Z,W⟫ = ⟪Y,Z⟫ * ⟪X,W⟫ - ⟪X,Z⟫ * ⟪Y,W⟫ := by
  have hf2 := hf.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  have hi (A T : V) := (he.self_of_nhds A T).symm.trans (hn A T)
  have hc := (projection hr hf2 he).self_of_nhds
  have h (A U : V) := projection_deriv hr hf he A U Z W
  have h₁ := h X Y
  have h₂ := h Y X
  have hsym := ((hf.fderiv_right (m := 2) (WithTop.coe_le_coe.mpr (le_top : (3 : ℕ∞) ≤ ⊤))).isSymmSndFDerivAt (by simp)).eq X Y
  rw [hsym] at h₁
  simp only [discrepancy hd hr hf2 hh he hn, real_inner_smul_left, normal hf2 hh,
    inner_sub_left, inner_add_left, ← hc, hi] at h₁ h₂
  simp only [sliceCurvature,inner_sub_left,inner_add_left]
  linarith only [h₁,h₂]

variable {m : Mark E} {g : Angular m} {p : SpherePath E} {i : V →L[ℝ] E}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
/-- Either endpoint really is the first fundamental form of a unit-valued
map in these coordinates. This does not require any isometry of σ itself. -/
theorem immersion (g : Angular m) (hi : ∀ X, ⟪position p,i X⟫ = 0)
    (he : p.1.val = 0 ∨ p.1.val = 1) :
    ∃ f : V → E, ContDiffAt ℝ ∞ f 0 ∧ (∀ᶠ v in 𝓝 0, ‖f v‖ = 1) ∧
      Pull (angular g (position p) i) p.1.val f 0 := by
  let φ := sphere (position p) i
  have hφ : ContDiffAt ℝ ∞ φ 0 := sphere_smooth _ _
  have hunit : ∀ᶠ v in 𝓝 (0:V), ‖φ v‖ = 1 := sphere_unit (by simp [position]) i hi
  have hd : ∀ᶠ v in 𝓝 (0:V), DifferentiableAt ℝ φ v :=
    ((hφ.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)).mono
      fun _ h => h.differentiableAt le_rfl
  rcases he with h|h
  · refine ⟨φ,hφ,hunit,?_⟩
    unfold Pull
    filter_upwards [hunit,hd,hunit.eventually_nhds] with v hv hf hx
    intro Y Z
    change g.h p.1.val (φ v) (fderiv ℝ φ v Y) (fderiv ℝ φ v Z) = _
    rw [h]
    exact g.first _ _ _ hv (tangent hf hx Y) (tangent hf hx Z)
  · refine ⟨m.σ ∘ φ,(m.smooth_σ _ hunit.self_of_nhds).comp _ hφ,
      hunit.mono (fun _ hv => m.norm_σ _ hv),?_⟩
    unfold Pull
    filter_upwards [hunit,hd,hunit.eventually_nhds] with v hv hf hx
    intro Y Z
    change g.h p.1.val (φ v) (fderiv ℝ φ v Y) (fderiv ℝ φ v Z) = _
    rw [h, fderiv_comp v ((m.smooth_σ _ hv).differentiableAt (by simp)) hf]
    exact g.last _ _ _ hv (tangent hf hx Y) (tangent hf hx Z)

theorem endpoint (hd : finrank ℝ E = finrank ℝ V + 1)
    (hi : ∀ X, ⟪position p,i X⟫ = 0)
    (hr : Regular (angular g (position p) i) C B (p.1.val,0))
    (hn : ∀ X Y, angular g (position p) i (p.1.val,0) X Y = ⟪X,Y⟫)
    (he : p.1.val = 0 ∨ p.1.val = 1) (X Y : V) (hXY : Orthonormal ℝ ![X,Y]) :
    ⟪sliceCurvature C (p.1.val,0) X Y Y,X⟫ = 1 := by
  obtain ⟨f,hf,hu,hp⟩ := immersion g hi he
  have hx : ‖X‖ = 1 := hXY.1 0
  have hy : ‖Y‖ = 1 := hXY.1 1
  have hxy : ⟪X,Y⟫ = 0 := hXY.2 (show (0:Fin 2) ≠ 1 by decide)
  rw [round hd hr hf hu hp hn, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    hx, hy, hxy, zero_mul,sub_zero, one_pow,one_mul]

#print axioms round
#print axioms immersion
#print axioms endpoint
end Diameter.RoundCheck
