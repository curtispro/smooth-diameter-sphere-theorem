import Formal.DirectReturnWarp

/-!
# Round equatorial slices in ambient coordinates

The angular map has image in the hyperplane orthogonal to a fixed unit
vector. Project to the kernel of its covector so that the unit-sphere
curvature theorem applies in the correct dimension. The induced angular
form is positive on a neighborhood by operator-norm continuity.
-/

noncomputable section
open Real Filter Topology Set Module
open scoped ContDiff RealInnerProductSpace
namespace Diameter.DirectReturn
open SliceChart
open QuotCheck (MetricNear block sec gram)
set_option maxHeartbeats 2400000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 4096

variable {V E : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {N : E} {z : V → E} {w : ℝ → ℝ} {s : ℝ}

def equator (z : V → E) (p : ℝ × V) : Form V :=
  (innerSL ℝ).bilinearComp (fderiv ℝ z p.2) (fderiv ℝ z p.2)

def polar (w : ℝ → ℝ) (z : V → E) := block (warp w (fun _ => 0) (equator z))

theorem equator_apply (p : ℝ × V) (X Y : V) :
    equator z p X Y = ⟪fderiv ℝ z p.2 X,fderiv ℝ z p.2 Y⟫ := rfl

theorem polar_apply (p X Y : ℝ × V) :
    polar w z p X Y = X.1 * Y.1 + w p.1 ^ 2 * equator z p X.2 Y.2 := rfl

private theorem pull_smooth {T W : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {p : T} {g : T → Form E} {D : T → W →L[ℝ] E}
    (hg : ContDiffAt ℝ ∞ g p) (hd : ContDiffAt ℝ ∞ D p) :
    ContDiffAt ℝ ∞ (fun y => (g y).bilinearComp (D y) (D y)) p := by
  have h : ContDiffAt ℝ ∞ (fun y => (ContinuousLinearMap.compL ℝ W E ℝ).flip (D y)) p :=
    contDiffAt_const.clm_apply hd
  exact h.clm_comp (hg.clm_comp hd)

theorem equator_smooth {p : ℝ × V} (hz : ContDiffAt ℝ ∞ z p.2) :
    ContDiffAt ℝ ∞ (equator z) p :=
  pull_smooth (g := fun _ => innerSL ℝ) contDiffAt_const
    ((hz.fderiv_right (m := ∞) (by simp)).comp p contDiffAt_snd)

theorem polar_smooth {p : ℝ × V} (hz : ContDiffAt ℝ ∞ z p.2) (hw : ContDiff ℝ ∞ w) :
    ContDiffAt ℝ ∞ (polar w z) p := by
  have he := equator_smooth (p := p) hz
  have hg : ContDiffAt ℝ ∞ (warp w (fun _ => 0) (equator z)) p :=
    ((hw.comp_contDiffAt p contDiffAt_fst).pow 2).smul he
  exact contDiffAt_const.add (pull_smooth (D := fun _ => ContinuousLinearMap.snd ℝ ℝ V)
    hg contDiffAt_const)

private def standard (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] : Form V := innerSL ℝ

private theorem close_pos {H : Form V} (h : ‖standard V - H‖ < 1) (X : V) (hx : X ≠ 0) :
    0 < H X X := by
  have hp := norm_pos_iff.mpr hx
  let D : Form V := standard V - H
  have hb : D X X < ‖X‖ ^ 2 := calc
    D X X ≤ ‖D X X‖ := le_trans (le_abs_self _) (Real.norm_eq_abs _).symm.le
    _ ≤ ‖D X‖ * ‖X‖ := (D X).le_opNorm X
    _ ≤ ‖D‖ * ‖X‖ * ‖X‖ := mul_le_mul_of_nonneg_right (D.le_opNorm X) hp.le
    _ < 1 * ‖X‖ * ‖X‖ := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right h hp) hp
    _ = ‖X‖ ^ 2 := by ring
  change ⟪X,X⟫ - H X X < ‖X‖ ^ 2 at hb
  rw [real_inner_self_eq_norm_sq] at hb
  linarith only [hb]

private theorem dist_helper {A : Type} [NormedAddCommGroup A] (a b : A)
    (h : dist a b < 1) : ‖b-a‖ < 1 := by
  rwa [← dist_eq_norm,dist_comm]

theorem polar_metric (hz : ∀ᶠ v in 𝓝 (0:V), ContDiffAt ℝ ∞ z v)
    (hn : ∀ X Y, ⟪fderiv ℝ z 0 X,fderiv ℝ z 0 Y⟫ = ⟪X,Y⟫)
    (hw : ContDiff ℝ ∞ w) (hp : 0 < w s) :
    MetricNear (polar w z) (s,0) := by
  have he : equator z (s,0) = standard V := by ext X Y; exact hn X Y
  have hc : ∀ᶠ y in 𝓝 (s,(0:V)), ‖standard V - equator z y‖ < 1 := by
    have hh := (equator_smooth (p := (s,0)) hz.self_of_nhds).continuousAt
    filter_upwards [hh.eventually (Metric.ball_mem_nhds _ zero_lt_one)] with q hq
    rw [← he]
    exact dist_helper (A := Form V) (equator z q) (equator z (s,0)) hq
  have hs : Tendsto Prod.snd (𝓝 (s,(0:V))) (𝓝 (0:V)) := continuousAt_snd
  have hf : Tendsto Prod.fst (𝓝 (s,(0:V))) (𝓝 s) := continuousAt_fst
  filter_upwards [hs.eventually hz, hc,
    hf.eventually (hw.continuous.continuousAt.eventually (lt_mem_nhds hp))] with p hq ha hb
  refine ⟨polar_smooth hq hw,?_,?_⟩
  · intro X hX
    rw [polar_apply]
    by_cases hx : X.2 = 0
    · have h : X.1 ≠ 0 := fun h => hX (Prod.ext h hx)
      rw [hx,map_zero,mul_zero,add_zero]
      exact mul_self_pos.mpr h
    · exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_pos (sq_pos_of_pos hb)
        (close_pos ha X.2 hx))
  · intro X Y
    rw [polar_apply,polar_apply,mul_comm X.1 Y.1,equator_apply,equator_apply,real_inner_comm]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]

theorem equator_round {C : ℝ × V → Coeff V} {S : ℝ × V → Endo V}
    (hd : finrank ℝ E = finrank ℝ V + 2) (hN : ‖N‖ = 1)
    (hz : ∀ᶠ v in 𝓝 (0:V), ContDiffAt ℝ ∞ z v ∧ ‖z v‖ = 1 ∧ ⟪N,z v⟫ = 0)
    (hn : ∀ X Y, ⟪fderiv ℝ z 0 X,fderiv ℝ z 0 Y⟫ = ⟪X,Y⟫)
    (hr : Regular (equator z) C S (0,0)) (X Y : V) :
    ⟪sliceCurvature C (0,0) X Y Y,X⟫ = ⟪X,X⟫*⟪Y,Y⟫-⟪X,Y⟫^2 := by
  let l := (innerSL ℝ N).toLinearMap
  let J := LinearMap.ker l
  have ly : l N = 1 := by change ⟪N,N⟫ = 1; rw [real_inner_self_eq_norm_sq,hN,one_pow]
  have hdim : finrank ℝ J = finrank ℝ V + 1 := by
    have hs : Function.Surjective l := fun a => ⟨a • N,by rw [map_smul,ly,smul_eq_mul,mul_one]⟩
    have he := LinearMap.finrank_range_add_finrank_ker l
    rw [LinearMap.range_eq_top.mpr hs,finrank_top,finrank_self,hd] at he
    change finrank ℝ (LinearMap.ker l) = _
    omega
  let P : E →ₗ[ℝ] E := LinearMap.id - l.smulRight N
  have eq (W : E) : P W = W - l W • N := rfl
  let Q := (P.codRestrict J (fun W => by
    change l (P W) = 0
    rw [eq,map_sub,map_smul,ly,smul_eq_mul,mul_one,sub_self])).toContinuousLinearMap
  let F := Q ∘ z
  have he : J.subtypeL ∘ F =ᶠ[𝓝 (0:V)] z := by
    filter_upwards [hz] with v hv
    change P (z v) = z v
    rw [eq,show l (z v) = 0 from hv.2.2,zero_smul,sub_zero]
  have hu : ∀ᶠ v in 𝓝 (0:V), ‖F v‖ = 1 := by
    filter_upwards [hz,he] with v hv hq
    change ‖(J.subtypeL ∘ F) v‖ = 1
    rw [hq,hv.2.1]
  have hf : ContDiffAt ℝ ∞ F 0 := Q.contDiff.contDiffAt.comp 0 hz.self_of_nhds.1
  have hp : RoundCheck.Pull (equator z) 0 F 0 := by
    filter_upwards [hz,he.eventuallyEq_nhds] with v hv hq
    have hF : DifferentiableAt ℝ F v := Q.differentiableAt.comp v (hv.1.differentiableAt (by simp))
    have h' := hq.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp v J.subtypeL.differentiableAt hF,J.subtypeL.fderiv] at h'
    intro U W
    rw [equator_apply,← h']
    rfl
  rw [RoundCheck.round hdim hr hf hu hp hn,mul_comm ⟪Y,Y⟫,real_inner_comm Y X,sq]

theorem polar_pos [Nontrivial V]
    (hd : finrank ℝ E = finrank ℝ V + 2) (hN : ‖N‖ = 1)
    (hz : ∀ᶠ v in 𝓝 (0:V), ContDiffAt ℝ ∞ z v ∧ ‖z v‖ = 1 ∧ ⟪N,z v⟫ = 0)
    (hn : ∀ X Y, ⟪fderiv ℝ z 0 X,fderiv ℝ z 0 Y⟫ = ⟪X,Y⟫)
    (hw : ContDiff ℝ ∞ w) (hi : Return.Interior w s)
    (X Y : ℝ × V) (hg : 0 < gram (polar w z) (s,0) X Y) :
    0 < sec (polar w z) (s,0) X Y := by
  have hs : ∀ᶠ q in 𝓝 ((0:ℝ),(0:V)), ∀ A B, equator z q A B = equator z q B A :=
    Eventually.of_forall fun _ _ _ => real_inner_comm _ _
  have hh := equator_smooth (p := ((0:ℝ),(0:V))) hz.self_of_nhds.1
  have hr := AngularProof.regular hh hs hn
  exact positive_warp hr hw hi hn (equator_round hd hN hz hn hr)
    (polar_metric (hz.mono fun _ h => h.1) hn hw hi.1) X Y hg

#print axioms polar_metric
#print axioms equator_round
#print axioms polar_pos
end Diameter.DirectReturn
