import Formal.QuotCheckProduct
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# From metric coefficients and a quotient cometric to the submersion data

The domain and target are finite-dimensional real normed chart spaces.
We derive the connection and lift, including their regularity. The only
relation assumed between the two metrics is the usual cometric identity
on covectors over a neighborhood.
-/
set_option maxHeartbeats 780000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4000
noncomputable section
open Filter Topology Module
open scoped ContDiff
namespace Diameter.QuotCheck
open SliceChart (Form Coeff)

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {g : E → Form E} {h : F → Form F} {P : E → F} {p : E}

structure MetricAt (g : E → Form E) (p : E) : Prop where
  smooth : ContDiffAt ℝ ∞ g p
  pos : ∀ U, U ≠ 0 → 0 < g p U U
  symm : ∀ U V, g p U V = g p V U

def MetricNear (g : E → Form E) (p : E) : Prop :=
  ∀ᶠ q in 𝓝 p, MetricAt g q

abbrev Hom (U J : Type*) [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup J] [NormedSpace ℝ J] := U →L[ℝ] J

open ContinuousLinearMap in
def first (A : Hom E (Form E)) : Hom E (Form E) :=
  (1/2:ℝ) • (A + A.flip - (flipₗᵢ ℝ E E ℝ).toContinuousLinearEquiv.toContinuousLinearMap.comp A.flip)

def gamma (g : E → Form E) (p : E) : Coeff E :=
  (ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ) E (g p).inverse).comp (first (fderiv ℝ g p))

def lift (P : E → F) (g : E → Form E) (h : F → Form F) (p : E) : F →L[ℝ] E :=
  (g p).inverse.comp (((h (P p)).comp (fderiv ℝ P p)).flip)

def charts (P : E → F) (g : E → Form E) (h : F → Form F) : Charts E F :=
  ⟨P,lift P g h,g,h,gamma g,gamma h⟩

def CoMetricAt (P : E → F) (g : E → Form E) (h : F → Form F) (p : E) : Prop :=
  ∀ ν : F →L[ℝ] ℝ, fderiv ℝ P p ((g p).inverse (ν.comp (fderiv ℝ P p))) =
    (h (P p)).inverse ν

theorem first_apply (A : Hom E (Form E)) (X Y Z : E) :
    first A X Y Z = (1/2:ℝ) * (A X Y Z + A Y X Z - A Z X Y) := rfl

theorem gamma_apply (X Y : E) :
    gamma g p X Y = (g p).inverse (first (fderiv ℝ g p) X Y) := rfl

private theorem post {U J : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ U]
    (T : U →ₗ[ℝ] J) {D : F → U} {q : F} (hd : ContDiffAt ℝ ∞ D q) :
    ContDiffAt ℝ ∞ (fun y => T (D y)) q :=
  (LinearMap.toContinuousLinearMap T).contDiff.contDiffAt.comp q hd

theorem first_smooth [FiniteDimensional ℝ E] {A : F → Hom E (Form E)} {q : F}
    (hA : ContDiffAt ℝ ∞ A q) : ContDiffAt ℝ ∞ (fun x => first (A x)) q := by
  let T : Hom E (Form E) →ₗ[ℝ] Hom E (Form E) := {
    toFun := first
    map_add' := by
      intro x y
      ext X Y Z
      simp only [first_apply,ContinuousLinearMap.add_apply]
      ring
    map_smul' := by
      intro r x
      ext X Y Z
      simp only [first_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,RingHom.id_apply]
      ring }
  exact post (U := Hom E (Form E)) (J := Hom E (Form E)) T hA

theorem MetricNear.dsym (h : MetricNear g p) (X Y Z : E) :
    fderiv ℝ g p X Y Z = fderiv ℝ g p X Z Y := by
  have hg := (h.self_of_nhds.smooth.differentiableAt (by simp)).hasFDerivAt
  have hd (U V : E) := (hg.clm_apply (hasFDerivAt_const U p (𝕜 := ℝ))).clm_apply
    (hasFDerivAt_const V p (𝕜 := ℝ))
  have he : (fun x => g x Y Z) =ᶠ[𝓝 p] (fun x => g x Z Y) :=
    h.mono fun _ hx => hx.symm Y Z
  have ht := congrArg (fun T : E →L[ℝ] ℝ => T X) he.fderiv_eq
  rw [(hd Y Z).fderiv,(hd Z Y).fderiv] at ht
  simpa only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.zero_apply, map_zero, zero_add] using ht

theorem MetricNear.torsion (h : MetricNear g p) (X Y : E) :
    gamma g p X Y = gamma g p Y X := by
  rw [gamma_apply,gamma_apply]
  congr 1
  ext Z
  rw [first_apply,first_apply,h.dsym Z X Y,add_comm]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

theorem MetricAt.invertible (a : MetricAt g p) : (g p).IsInvertible := by
  have hi : Function.Injective (g p) := by
    intro U V huv
    by_contra hn
    have h := a.pos (U-V) (sub_ne_zero.mpr hn)
    rw [map_sub (g p) U V, huv, sub_self, ContinuousLinearMap.zero_apply] at h
    exact lt_irrefl _ h
  let f : (Module.Dual ℝ E) ≃ₗ[ℝ] (E →L[ℝ] ℝ) := LinearMap.toContinuousLinearMap
  have fd : finrank ℝ E = finrank ℝ (E →L[ℝ] ℝ) := by
    rw [← f.finrank_eq,Subspace.dual_finrank_eq]
  have hb : Function.Bijective (g p).toLinearMap :=
    ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank fd).mp hi⟩
  exact ⟨(LinearEquiv.ofBijective (g p).toLinearMap hb).toContinuousLinearEquiv,rfl⟩

theorem MetricAt.gamma_smooth (a : MetricAt g p) : ContDiffAt ℝ ∞ (gamma g) p := by
  have ha := (a.invertible.contDiffAt_map_inverse (n := ∞)).comp p a.smooth
  have hd := a.smooth.fderiv_right (m := ∞) (by simp)
  have hb := post (U := Hom (Hom E ℝ) E) (J := Hom (Form E) (Hom E E))
    (ContinuousLinearMap.compL ℝ E (Hom E ℝ) E).toLinearMap ha
  exact hb.clm_comp (first_smooth hd)

theorem MetricNear.compat (a : MetricNear g p) (X Y Z : E) :
    fderiv ℝ g p X Y Z = g p (gamma g p X Y) Z + g p Y (gamma g p X Z) := by
  have hi := a.self_of_nhds.invertible
  have hl (U V W : E) : g p (gamma g p U V) W = first (fderiv ℝ g p) U V W := by
    rw [gamma_apply]
    exact DFunLike.congr_fun (hi.inverse_apply_eq.mp rfl).symm W
  rw [a.self_of_nhds.symm Y,hl,hl,first_apply,first_apply,a.dsym X Z Y]
  ring

theorem lift_smooth (hp : ContDiffAt ℝ ∞ P p) (a : MetricAt g p) (b : MetricAt h (P p)) :
    ContDiffAt ℝ ∞ (lift P g h) p := by
  have ha := (a.invertible.contDiffAt_map_inverse (n := ∞)).comp p a.smooth
  have hd := (b.smooth.comp p hp).clm_comp (hp.fderiv_right (m := ∞) (by simp))
  have hf := post (U := Hom E (Hom F ℝ)) (J := Hom F (Hom E ℝ))
    (ContinuousLinearMap.flipₗᵢ ℝ E F ℝ).toLinearEquiv.toLinearMap hd
  exact ha.clm_comp hf

omit [FiniteDimensional ℝ F] in
theorem lift_dual (a : MetricAt g p) (U : E) (X : F) :
    g p U (lift P g h p X) = h (P p) (fderiv ℝ P p U) X := by
  rw [a.symm]
  unfold lift
  rw [ContinuousLinearMap.comp_apply]
  exact DFunLike.congr_fun (a.invertible.inverse_apply_eq.mp rfl).symm U

omit [FiniteDimensional ℝ E] in
theorem lift_proj (b : MetricAt h (P p)) (hp : CoMetricAt P g h p) (X : F) :
    fderiv ℝ P p (lift P g h p X) = X := by
  have hx : (h (P p) X).comp (fderiv ℝ P p) = ((h (P p)).comp (fderiv ℝ P p)).flip X := by
    ext Y
    exact b.symm X _
  unfold lift
  rw [ContinuousLinearMap.comp_apply, ← hx, hp]
  exact b.invertible.inverse_apply_eq.mpr rfl

structure Submersion (P : E → F) (g : E → Form E) (h : F → Form F) (p : E) : Prop where
  total : MetricNear g p
  base : MetricNear h (P p)
  smooth : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ P q
  cometric : ∀ᶠ q in 𝓝 p, CoMetricAt P g h q

theorem Submersion.regular (e : Submersion P g h p) : (charts P g h).Regular p := by
  have hs := e.smooth.self_of_nhds
  have a := e.total.self_of_nhds
  have b := e.base.self_of_nhds
  refine ⟨?_, (lift_smooth hs a b).of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)), b.gamma_smooth.differentiableAt (by simp),
    a.gamma_smooth.differentiableAt (by simp)⟩
  have hp : Tendsto P (𝓝 p) (𝓝 (P p)) := hs.continuousAt
  filter_upwards [eventually_eventually_nhds.mpr e.total,
    hp.eventually (eventually_eventually_nhds.mpr e.base), e.smooth, e.cometric]
    with q ha hb hq hc
  have ga := ha.self_of_nhds
  have gb := hb.self_of_nhds
  exact ⟨hq.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)), (lift_smooth hq ga gb).differentiableAt (by simp),
    ga.smooth.differentiableAt (by simp), gb.smooth.differentiableAt (by simp),
    ga.symm,ga.pos,gb.symm,MetricNear.torsion ha,MetricNear.torsion hb,
    MetricNear.compat ha,MetricNear.compat hb,lift_proj gb hc, lift_dual ga⟩

def num (g : E → Form E) (p X Y : E) :=
  g p (curvature (gamma g) p X Y Y) X

def gram (g : E → Form E) (p X Y : E) :=
  g p X X * g p Y Y - g p X Y ^ 2

def sec (g : E → Form E) (p X Y : E) := num g p X Y / gram g p X Y

theorem Submersion.positive (e : Submersion P g h p)
    (ht : ∀ U V, 0 < gram g p U V → 0 < num g p U V)
    (X Y : F) (hgram : 0 < gram h (P p) X Y) : 0 < sec h (P p) X Y := by
  apply div_pos _ hgram
  apply lt_of_lt_of_le _ (e.regular.comparison X Y)
  apply ht
  have hi (A B : F) : g p (lift P g h p A) (lift P g h p B) = h (P p) A B :=
    e.regular.basic.lift_inner A B
  change 0 < gram g p (lift P g h p X) (lift P g h p Y)
  simpa only [gram, hi] using hgram

theorem cometric_of_pullback (a : MetricAt g p) (b : MetricAt h (P p))
    (surj : Function.Surjective (fderiv ℝ P p))
    (pb : ∀ U V, g p U V = h (P p) (fderiv ℝ P p U) (fderiv ℝ P p V)) :
    CoMetricAt P g h p := by
  intro ν
  symm
  apply b.invertible.inverse_apply_eq.mpr
  ext Y
  obtain ⟨V,rfl⟩ := surj Y
  rw [← pb]
  have hl (v : E →L[ℝ] ℝ) : v = g p ((g p).inverse v) := a.invertible.inverse_apply_eq.mp rfl
  exact DFunLike.congr_fun (hl (ν.comp (fderiv ℝ P p))) V

theorem pullback_num (a : MetricNear g p) (b : MetricNear h (P p))
    (hs : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ P q)
    (hb : ∀ᶠ q in 𝓝 p, Function.Bijective (fderiv ℝ P q))
    (pb : ∀ᶠ q in 𝓝 p, ∀ U V, g q U V = h (P q) (fderiv ℝ P q U) (fderiv ℝ P q V))
    (U V : E) :
    num g p U V = num h (P p) (fderiv ℝ P p U) (fderiv ℝ P p V) := by
  have hp : Tendsto P (𝓝 p) (𝓝 (P p)) := hs.self_of_nhds.continuousAt
  have e : Submersion P g h p := by
    refine ⟨a,b,hs,?_⟩
    filter_upwards [a,hp.eventually b,hb,pb] with q u v w z
    exact cometric_of_pullback u v w.2 z
  let c := charts P g h
  have r : c.Regular p := e.regular
  have hi : Function.Injective (fderiv ℝ c.P p) := hb.self_of_nhds.1
  have he (X : E) : c.L p (fderiv ℝ c.P p X) = X :=
    hi (r.basic.eqs.proj _)
  have hv (X Y : F) : c.Q p X Y = 0 :=
    hi ((r.basic.kernel X Y).trans (map_zero _).symm)
  have hn := r.numerator (fderiv ℝ c.P p U) (fderiv ℝ c.P p V)
  rw [he,he,hv,map_zero,mul_zero,add_zero] at hn
  exact hn.symm

omit [FiniteDimensional ℝ F] in
/-- Transport the quotient cometric along an isometry between points
on a fiber. At (x,v), take the differential of the action by v⁻¹. -/
theorem transfer {q : E} (a : MetricAt g p) (b : MetricAt g q)
    (d : E →L[ℝ] E) (hd : Function.Surjective d)
    (hp : P p = P q) (hp' : ∀ U, fderiv ℝ P q (d U) = fderiv ℝ P p U)
    (iso : ∀ U V, g q (d U) (d V) = g p U V)
    (hq : CoMetricAt P g h q) : CoMetricAt P g h p := by
  intro ν
  rw [hp, ← hq ν, ← hp']
  congr 1
  symm
  apply b.invertible.inverse_apply_eq.mpr
  ext W
  obtain ⟨V,rfl⟩ := hd W
  rw [ContinuousLinearMap.comp_apply, hp', iso]
  have hl (v : E →L[ℝ] ℝ) : v = g p ((g p).inverse v) := a.invertible.inverse_apply_eq.mp rfl
  exact DFunLike.congr_fun (hl (ν.comp (fderiv ℝ P p))) V


#print axioms Submersion.regular
#print axioms Submersion.positive
#print axioms transfer
#print axioms pullback_num
end Diameter.QuotCheck
