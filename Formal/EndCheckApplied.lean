import Formal.EndCheckStages
import Formal.EndCheckAction

/-!
# The two fixed poles during removal of the action

The horizontal lift computes the actual quotient. The resulting metric
is jointly smooth to the endpoint of the return, where it equals the
base metric. We apply these calculations to the two profiles given by
the gluing construction and to the quaternionic tangent representation.
-/
noncomputable section
open Real Set Filter Topology
open scoped ContDiff RealInnerProductSpace InnerProduct
namespace Diameter.EndCheck
open Return
variable {f g : ℝ → ℝ} {t : ℝ}

namespace Stage
variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace E] [CompleteSpace V]
    (L₀ : Action E V)

theorem met_joint (hf : ContDiff ℝ ∞ f) (hp : Pole f) (hg : ContDiff ℝ ∞ g)
    (he : EvenGerm g) (h0 : 0 < g 0) (ht : t ∈ Icc (0:ℝ) 1) :
    ContDiffAt ℝ ∞ (fun p : ℝ × E => met f (coeff g p.1) L₀ p.2) (t,0) := by
  have hi : (op f (0:E)).IsInvertible := by
    rw [op_zero]; exact ⟨ContinuousLinearEquiv.refl ℝ E,rfl⟩
  have hb : ContDiffAt ℝ ∞ (fun z : E => (op f z).inverse) 0 :=
    hi.contDiffAt_map_inverse.comp (0:E) (op_smooth hf hp).contDiffAt
  let a : (E →L[ℝ] V) ≃ₗᵢ[ℝ] (V →L[ℝ] E) := ContinuousLinearMap.adjoint
  have ha : ContDiffAt ℝ ∞ (fun z : E => (L₀ z)†) 0 :=
    a.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contDiffAt.comp 0 L₀.contDiff.contDiffAt
  have hc : ContDiffAt ℝ ∞ (fun p : ℝ × E => co f (coeff g p.1) L₀ p.2) (t,0) :=
    (hb.comp (f := Prod.snd) (t,(0:E)) contDiffAt_snd).add ((coeff_joint hg he h0 ht).smul
      ((ha.clm_comp L₀.contDiff.contDiffAt).comp (f := Prod.snd) (t,(0:E)) contDiffAt_snd))
  have h : (co f (coeff g t) L₀ 0).IsInvertible := by
    rw [co_zero]; exact ⟨ContinuousLinearEquiv.refl ℝ E,rfl⟩
  exact h.contDiffAt_map_inverse.comp (t,(0:E)) hc

theorem met_finish {z : E} (g : ℝ → ℝ) (h : (op f z).IsInvertible) :
    met f (coeff g 1) L₀ z = op f z := by
  rw [met,co,coeff_finish,zero_smul,add_zero]
  exact ContinuousLinearMap.inverse_eq
    (ContinuousLinearMap.ext (undo' h)) (ContinuousLinearMap.ext (undo h))

variable [FiniteDimensional ℝ E]

theorem quotient_near (hf : ContDiff ℝ ∞ f) (hp : Pole f)
    (hg : ContDiff ℝ ∞ g) (h0 : 0 < g 0) (ht : t ∈ Ico (0:ℝ) 1) :
    ∀ᶠ z in 𝓝 (0:E), let r := g ‖z‖ + t/(1-t)
                      let l := lift L₀ f (coeff g t) z
                      0 < r ∧ ∀ X Y : E, Down L₀ z (l X) = X ∧
                      (∀ p, Down L₀ z p = 0 → total f r z (l X) p = 0) ∧
                      total f r z (l X) (l Y) = entry f (coeff g t) L₀ X Y z := by
  have hc : Continuous (fun z : E => g ‖z‖) := hg.continuous.comp continuous_norm
  have hv : 0 < g ‖(0:E)‖ := by simpa using h0
  filter_upwards [op_positive hf hp,hc.continuousAt.eventually
    (lt_mem_nhds hv)] with z hz h
  have h' : 0 < g ‖z‖ + t/(1-t) := add_pos_of_pos_of_nonneg h
    (div_nonneg ht.1 (sub_nonneg.mpr ht.2.le))
  exact ⟨h',submersion hz h' (coeff_raised g ht.2 z)⟩

def Full (L₀ : Action E V) (f g : ℝ → ℝ) (t : ℝ) :=
  Certified L₀ f (coeff g t) ∧
  ContDiffAt ℝ ∞ (fun p : ℝ × E => met f (coeff g p.1) L₀ p.2) (t,0) ∧
  ∀ᶠ z in 𝓝 (0:E), met f (coeff g 1) L₀ z = op f z

theorem full (ha : ∀ X, L₀ X X = 0) (hf : ContDiff ℝ ∞ f) (hp : Pole f)
    (hg : ContDiff ℝ ∞ g) (he : EvenGerm g) (h0 : 0 < g 0) (ht : t ∈ Icc (0:ℝ) 1) :
    Full L₀ f g t :=
  ⟨removal ha hf hp hg he h0 ht,met_joint L₀ hf hp hg he h0 ht,
    (op_positive hf hp).mono (fun _ hz => met_finish L₀ g hz.inv)⟩

end Stage
namespace Polar
open Diameter.Differential

theorem project_down (z : Tang) (p : Tang × Lie) :
    fderiv ℝ P (emb z,1) (emb p.1,p.2.val) = emb (Stage.Down L₀ z p) := by
  have h : (L₀ z)† = K₀ z := ContinuousLinearMap.adjoint_adjoint (K₀ z)
  rw [Stage.Down,h,project_deriv]

theorem removal_both {L ε A : ℝ} (G : Splice.Good L ε A f g) (ht : t ∈ Icc (0:ℝ) 1) :
    Stage.Full L₀ f g t ∧ Stage.Full L₀ (fun r => f (L-r)) (fun r => g (L-r)) t := by
  have hL : 0 < L := by linarith [G.room,Real.pi_pos]
  have hN := G.positive 0 ⟨le_rfl,hL.le⟩
  have hS : 0 < g (L-0) := by simpa using G.positive L ⟨hL.le,le_rfl⟩
  have hf : ContDiff ℝ ∞ (fun r => f (L-r)) := G.smoothF.comp (contDiff_const.sub contDiff_id)
  have hg : ContDiff ℝ ∞ (fun r => g (L-r)) := G.smoothW.comp (contDiff_const.sub contDiff_id)
  exact ⟨Stage.full L₀ alternating G.smoothF G.northPole G.smoothW G.northEven hN ht,
    Stage.full L₀ alternating hf G.southPole hg G.southEven hS ht⟩

#print axioms project_down
#print axioms Stage.quotient_near
#print axioms removal_both
end Polar
end Diameter.EndCheck
