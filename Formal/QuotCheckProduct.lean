import Formal.QuotCheck
import Formal.DoubleWarp

/-!
# Direct application to the product-connection region

The data specify smooth local submersion charts and the total metric
coefficients, not a horizontal curvature comparison, graph, or orbital
normal condition. The requirement on the infinitesimal action is that
its vectors are in the kernel of the differential of the projection.
-/

open Filter Topology
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace Diameter.QuotCheck.Product
open DoubleWarp (Triple)
open Charts
variable {E V B : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup B] [NormedSpace ℝ B]
  {F r : ℝ → ℝ} {s : ℝ} {c : Charts (Triple E V) B}

def Coefficients (c : Charts (Triple E V) B) (F r : ℝ → ℝ) (s : ℝ) : Prop :=
  ∀ᶠ q in 𝓝 ((s,0,0) : Triple E V), ∀ Y Z,
    c.g q Y Z = DoubleWarp.metric F r (F s) (r s) q Y Z

local notation "O" => ((s,0,0) : Triple E V)

theorem line (p X : Triple E V) :
    HasDerivAt (DoubleWarp.affine p X) X 0 := by
  change HasDerivAt (fun t : ℝ => p + t • X) X 0
  simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const X).const_add p)

theorem at_zero (p X : Triple E V) : DoubleWarp.affine p X 0 = p := by
  change p + (0:ℝ) • X = p
  simp

theorem compat {p : Triple E V} (e : c.EquationsAt p) (X Y Z : Triple E V) :
    HasDerivAt (fun t => c.g (DoubleWarp.affine p X t) Y Z)
      (c.g p (c.D p X Y) Z + c.g p Y (c.D p X Z)) 0 := by
  have hg := DifferentiableAt.hasFDerivAt (f := c.g) (𝕜 := ℝ) e.g1
  have hd := (hg.clm_apply (hasFDerivAt_const Y p (𝕜 := ℝ))).clm_apply
    (hasFDerivAt_const Z p (𝕜 := ℝ))
  refine (hd.comp_hasDerivAt_of_eq 0 (line p X) (at_zero p X).symm).congr_deriv ?_
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.zero_apply, map_zero, zero_add, e.metG]

variable (e : c.Regular (s,0,0)) (h : Coefficients c F r s)
  (hF : 0 < F s) (hr : 0 < r s)
  (dF : Differentiable ℝ F) (dr : Differentiable ℝ r)
include h hF hr

theorem value (X Y : Triple E V) :
    c.g O X Y = DoubleWarp.pair X Y :=
  (h.self_of_nhds X Y).trans (DoubleWarp.metric_center hF hr X Y)

include e dF dr

theorem christoffel :
    ∀ᶠ q in 𝓝 O, ∀ X Y, c.D q X Y = DoubleWarp.gamma F r (F s) (r s) q X Y := by
  have ha : ∀ᶠ q in 𝓝 O, 0 < DoubleWarp.heightSq (F s) q.2.1 :=
    (show Continuous (fun q : Triple E V => DoubleWarp.heightSq (F s) q.2.1)
      from continuous_const.sub ((continuous_snd.fst).inner (continuous_snd.fst))).continuousAt.eventually
        (lt_mem_nhds (by simpa [DoubleWarp.heightSq] using sq_pos_of_pos hF))
  have hb : ∀ᶠ q in 𝓝 O, 0 < DoubleWarp.heightSq (r s) q.2.2 :=
    (show Continuous (fun q : Triple E V => DoubleWarp.heightSq (r s) q.2.2)
      from continuous_const.sub ((continuous_snd.snd).inner (continuous_snd.snd))).continuousAt.eventually
        (lt_mem_nhds (by simpa [DoubleWarp.heightSq] using sq_pos_of_pos hr))
  have h₁ : ∀ᶠ q in 𝓝 O, 0 < F q.1 :=
    (dF.continuous.comp continuous_fst).continuousAt.eventually (lt_mem_nhds hF)
  have h₂ : ∀ᶠ q in 𝓝 O, 0 < r q.1 :=
    (dr.continuous.comp continuous_fst).continuousAt.eventually (lt_mem_nhds hr)
  filter_upwards [ha,hb,h₁,h₂,e.basic,eventually_eventually_nhds.mpr h] with q a b u v eq hg
  have hd := DoubleWarp.gamma_unique hF hr a b u v (dF _) (dr _)
    (fun X Y => c.D q X Y) eq.symD (by
      intro X Y Z
      have he : Tendsto (DoubleWarp.affine q X) (𝓝 0) (𝓝 q) :=
        by simpa only [at_zero] using (line q X).continuousAt.tendsto
      rw [← hg.self_of_nhds, ← hg.self_of_nhds]
      refine (compat eq X Y Z).congr_of_eventuallyEq ?_
      filter_upwards [he.eventually hg] with t ht
      exact (ht Y Z).symm)
  exact fun X Y => congrFun (congrFun hd X) Y

theorem iterated (X Y Z : Triple E V) :
    fderiv ℝ c.D O X Y Z + c.D O X (c.D O Y Z) = DoubleWarp.iterated F r s X Y Z := by
  have hd := DifferentiableAt.hasFDerivAt (f := c.D) (𝕜 := ℝ) e.dD
  have hc := christoffel e h hF hr dF dr
  have hd' := (hd.clm_apply (hasFDerivAt_const Y O (𝕜 := ℝ))).clm_apply
    (hasFDerivAt_const Z O (𝕜 := ℝ))
  have hf : HasDerivAt (fun t => c.D (DoubleWarp.affine O X t) Y Z) (fderiv ℝ c.D O X Y Z) 0 := by
    refine (hd'.comp_hasDerivAt_of_eq 0 (line O X) (at_zero O X).symm).congr_deriv ?_
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.zero_apply, map_zero, zero_add]
  have he : Tendsto (DoubleWarp.affine O X) (𝓝 0) (𝓝 O) := by
    simpa only [at_zero] using (line O X).continuousAt.tendsto
  have hh : (fun t => DoubleWarp.gamma F r (F s) (r s) (DoubleWarp.affine O X t) Y Z) =ᶠ[𝓝 0]
      (fun t => c.D (DoubleWarp.affine O X t) Y Z) :=
    (he.eventually hc).mono fun _ hq => (hq Y Z).symm
  rw [DoubleWarp.iterated, (hf.congr_of_eventuallyEq hh).deriv, hc.self_of_nhds, hc.self_of_nhds]

theorem curvature_top (X Y : Triple E V) :
    c.g O (curvature c.D O X Y Y) X = DoubleWarp.numerator F r s X Y := by
  rw [curvature, iterated e h hF hr dF dr, iterated e h hF hr dF dr, h.self_of_nhds]
  rfl

omit dF dr in
theorem normal (K : V →L[ℝ] E)
    (ha : ∀ w : V, fderiv ℝ c.P O (0, F s • K w, r s • w) = 0)
    (X : B) : DoubleWarp.NormalToOrbit K (F s) (r s) (c.L O X) := by
  intro w
  rw [← value h hF hr, e.basic.eqs.symG, e.basic.eqs.dual, ha, map_zero]
  rfl

variable [CompleteSpace E] [CompleteSpace V]

theorem quotient_positive
    (df' : DifferentiableAt ℝ (deriv F) s) (dr' : DifferentiableAt ℝ (deriv r) s)
    (rad : 4 * F s ^ 2 * max (deriv (deriv r) s) 0 / r s ^ 3 < -deriv (deriv F) s / F s)
    (ang : 8 * F s * max (deriv F s * deriv r s) 0 / r s ^ 3 <
      (1 - (deriv F s) ^ 2) / F s ^ 2)
    (hs : |deriv r s| < 1) (K : V →L[ℝ] E) (hK : ∀ w, ‖K w‖ ≤ 2 * ‖w‖)
    (ha : ∀ w : V, fderiv ℝ c.P O (0, F s • K w, r s • w) = 0)
    (X Y : B)
    (hgram : 0 < c.h (c.P O) X X * c.h (c.P O) Y Y - c.h (c.P O) X Y ^ 2) :
    0 < c.h (c.P O) (curvature c.C (c.P O) X Y Y) X /
        (c.h (c.P O) X X * c.h (c.P O) Y Y - c.h (c.P O) X Y ^ 2) := by
  apply div_pos _ hgram
  apply lt_of_lt_of_le _ (e.comparison X Y)
  rw [curvature_top e h hF hr dF dr]
  apply DoubleWarp.positive_horizontal hF hr (dF _) df' (dr _) dr' rad ang hs K hK _ _
    (normal e h hF hr K ha X) (normal e h hF hr K ha Y)
  simpa only [← value h hF hr,e.basic.lift_inner] using hgram

#print axioms quotient_positive
end Diameter.QuotCheck.Product
