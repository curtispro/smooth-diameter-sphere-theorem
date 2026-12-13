import Formal.AngularDisk

/-!
# The plane tests in preferred Cartesian coordinates

In the north disk we apply the actual differential of the local
parameterization to the two test vectors and check the span and area.
-/

noncomputable section
open Real Filter Topology Set Module Bundle Manifold
open scoped RealInnerProductSpace ContDiff
namespace Diameter.AngularProof
open MarkedDouble PathConstants ExplicitDisk
open CoveredPath (sphere sphere_smooth sphere_zero sphere_deriv)
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000

variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {m : Mark E} {g : Angular m} {b : Schedule}

namespace Panel
variable {p : SpherePath E} (t : Panel g V p) {s : ℝ}

theorem disk_smooth_near (s : ℝ) :
    ∀ᶠ q in 𝓝 (s,(0:V)), ContDiffAt ℝ ∞ t.disk q := by
  have hc : Continuous (fun q : ℝ × V => ⟪t.i q.2,t.i q.2⟫) :=
    (t.i.continuous.comp continuous_snd).inner (t.i.continuous.comp continuous_snd)
  filter_upwards [(hc.continuousAt (x := (s,(0:V)))).eventually
    (gt_mem_nhds (by dsimp; simp : ⟪t.i (s,(0:V)).2,t.i (s,(0:V)).2⟫ < 1))] with q hq
  have hi : ContDiffAt ℝ ∞ t.i q.2 := t.i.contDiff.contDiffAt
  have hf : ContDiffAt ℝ ∞ (sphere (position p) t.i) q.2 :=
    (((contDiffAt_const.sub (hi.inner ℝ hi)).sqrt (sub_pos.mpr hq).ne').smul
      contDiffAt_const).add hi
  exact contDiffAt_fst.smul (hf.comp q contDiffAt_snd)

theorem disk_near [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]
    (hs : 0 < s) : ∀ᶠ q in 𝓝 (s,(0:V)), Function.Bijective (fderiv ℝ t.disk q) := by
  have hi := t.disk_invertible hs
  have hd := ((t.disk_smooth s).fderiv_right (m := ∞) (by simp)).continuousAt
  have hc := (hi.contDiffAt_map_inverse (n := ∞)).continuousAt.comp hd
  have hn : (fderiv ℝ t.disk (s,0)).inverse ≠ 0 := by
    obtain ⟨v,hv⟩ := exists_ne (0:ℝ × V)
    have he := (hi.inverse_apply_eq (x := v) (y := fderiv ℝ t.disk (s,0) v)).mpr rfl
    intro hz
    rw [hz, ContinuousLinearMap.zero_apply] at he
    exact hv he.symm
  filter_upwards [hc.eventually (isOpen_ne.mem_nhds hn)] with q hq
  have h : (fderiv ℝ t.disk q).IsInvertible := by
    by_contra he
    exact hq (ContinuousLinearMap.inverse_of_not_isInvertible he)
  obtain ⟨e,he⟩ := h
  rw [← he]
  exact e.bijective

theorem preferred_planes {u : ℝ → ℝ}
    (hs : s ∈ Ioo 0 b.L) (hg : t.Germ b s u) (h : t.Planes b s u)
    (P : Submodule ℝ E) (hP : finrank ℝ P = 2) :
    ∃ U W : ℝ × V,
      Submodule.span ℝ {fderiv ℝ t.disk (s,0) U,fderiv ℝ t.disk (s,0) W} = P ∧
      (let G := N g b (s • position p)
       let X := fderiv ℝ t.disk (s,0) U
       let Y := fderiv ℝ t.disk (s,0) W
       G X X * G Y Y - (G X Y)^2 = 1) ∧
      1 < SliceChart.sectional (SliceChart.warp b.w u t.H)
         (SliceChart.pull u t.C) (SliceChart.shape b.w u t.B) (s,0) U W := by
  let D := (fderiv ℝ t.disk (s,0)).toLinearMap
  let Q := P.comap D
  have he : Q.map D = P := by
    ext Z
    constructor
    · rintro ⟨U,hU,rfl⟩
      exact hU
    · intro hz
      obtain ⟨U,rfl⟩ := (t.disk_bijective hs.1).2 Z
      exact ⟨U,hz,rfl⟩
  have hr : finrank ℝ Q = 2 := by
    rw [(Submodule.equivMapOfInjective D (t.disk_bijective hs.1).1 Q).finrank_eq, he, hP]
  have hR : finrank ℝ (Q.map t.lift) = 2 :=
    (Submodule.equivMapOfInjective t.lift t.lift_injective Q).finrank_eq.symm.trans hr
  have ht : ∀ Z ∈ Q.map t.lift, ⟪position p,Z.2⟫ = 0 := by
    rintro _ ⟨U,_,rfl⟩
    exact t.tangent U.2
  obtain ⟨U,W,hspan,hgram,hcurv⟩ := h _ hR ht
  have hq : Submodule.span ℝ {U,W} = Q := by
    rw [← Submodule.comap_map_eq_of_injective t.lift_injective Q, ← hspan,
      ← image_singleton, ← image_insert_eq, ← Submodule.map_span,
      Submodule.comap_map_eq_of_injective t.lift_injective]
  refine ⟨U,W,?_,?_,hcurv⟩
  · rw [← he, ← hq, Submodule.map_span, image_insert_eq, image_singleton]
    rfl
  · have hcart := (t.disk_germ hs hg).self_of_nhds
    have hprod := hg.self_of_nhds.2
    have hmid (X Y : ℝ × V) :
        N g b (s • position p) (fderiv ℝ t.disk (s,0) X) (fderiv ℝ t.disk (s,0) Y) =
          g.tensor b (s,position p) (t.lift X) (t.lift Y) := by
      have heq := (hcart X Y).symm.trans (hprod X Y)
      rwa [t.lift_eq,t.lift_eq,t.disk_zero,
        show t.product (s,0) = (s,position p) by simp [product]] at heq
    dsimp only
    simp only [hmid]
    exact hgram

#print axioms preferred_planes
#print axioms disk_near
end Panel
end Diameter.AngularProof
