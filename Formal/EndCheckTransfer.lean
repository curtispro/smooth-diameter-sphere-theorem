import Formal.EndCheckEmbed
import Formal.EndCheckCommute
import Formal.DirectMetric
import Formal.DirectReturnPoint

/-!
# Curvature transfer for an actual pole of the product quotient

The differential of the sphere chart, followed by the original frame,
pulls the ambient scalar product back to the rotational base metric.
The cometric intertwining identity then supplies the exact metric germ
on the quotient. Every normalized parametrization through the pole can
therefore be tested by the common coordinate change theorem.
-/
noncomputable section
open Real Filter Topology Set Module
open scoped ContDiff RealInnerProductSpace InnerProduct
namespace Diameter.EndCheck.Polar
open TwistMark TwistNorth ExpSphere
open TwistMetric (Base infinitesimal)
open QuotCheck (tensorCoord PointTest)
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2600000
set_option maxRecDepth 4700

instance nontrivialTang : Nontrivial Tang :=
  Module.finrank_pos_iff.mp (by rw [dim]; norm_num : 0 < Module.finrank ℝ Tang)

variable {B : Base} {P : Space} {b : ℝ} {f g : ℝ → ℝ}

theorem local_pull {z : Tang} (hK : ∀ a, infinitesimal P a = 0)
    (hp : Positive (op f z)) (hr : 0 < B.r (chart P incl b z))
    (hg : B.r (chart P incl b z) = g ‖z‖)
    (hj : tensorCoord B.underlying (chart P incl b) z = cart f z) :
    tensorCoord (B.tensor 0) (chart P incl b) z = Stage.quotientForm f (Stage.coeff g 0) L₀ z := by
  let x := chart P incl b z
  let J := (B.W x).comp (fderiv ℝ (chart P incl b) z)
  have hJ (X Y : Tang) : ⟪J X,J Y⟫ = cart f z X Y :=
    congrArg (fun M : Form Tang => M X Y) hj
  have hK' (q : Lie) : J (((L₀ z)†) q) = B.k x q := by
    have he : (L₀ z)† = K₀ z := ContinuousLinearMap.adjoint_adjoint (K₀ z)
    rw [he]
    exact congrArg (B.W x) (chart_K hK b z q)
  have hm : Stage.coeff g 0 z = ((B.r x)^2)⁻¹ := by rw [Stage.coeff_start,show B.r x = _ from hg]
  apply ContinuousLinearMap.ext
  intro X
  apply ContinuousLinearMap.ext
  intro Y
  change ⟪B.m 0 x (J X),J Y⟫ = _
  rw [TwistMetric.Base.m,zero_smul ℝ (B.c x)]
  exact commute hp hr hm hJ hK' X Y

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Nontrivial V]

theorem local_test (hK : ∀ a, infinitesimal P a = 0)
    (hy : ∀ z, ‖chart P incl b z‖ = 1)
    (hf : ContDiff ℝ ∞ f) (hp : Return.Pole f)
    (hg : ContDiff ℝ ∞ g) (he : EvenGerm g)
    (hr : (fun z => B.r (chart P incl b z)) =ᶠ[𝓝 0] fun z => g ‖z‖)
    (hj : tensorCoord B.underlying (chart P incl b) =ᶠ[𝓝 0] cart f)
    (hd : finrank ℝ V = 6) : PointTest V (B.tensor 0) P := by
  have h0 : 0 < g 0 := by
    have eq : B.r (chart P incl b 0) = g ‖(0:Tang)‖ := hr.eq_of_nhds
    rw [norm_zero] at eq
    rw [← eq]
    exact B.radius _ (hy _)
  have hh : tensorCoord (B.tensor 0) (chart P incl b) =ᶠ[𝓝 0]
      Stage.quotientForm f (Stage.coeff g 0) L₀ := by
    filter_upwards [op_positive (E := Tang) hf hp,hr,hj] with z hz h₁ h₂
    exact local_pull hK hz (B.radius _ (hy z)) h₁ h₂
  have h₁ : finrank ℝ V = finrank ℝ Tang := hd.trans dim.symm
  have h₂ : finrank ℝ Space = finrank ℝ Tang + 1 := by rw [real_dimension,dim]
  have hu : (0:ℝ) ∈ Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  have h := DirectReturn.test h₁ h₂ (ExpSphere.smooth P incl b).contDiffAt
    (Eventually.of_forall hy) hh (Stage.removal_metric L₀ hf hp hg he h0 hu)
    (fun X Y h => div_pos (Stage.removal_num L₀ hf hp hg he h0 hu alternating X Y h) h)
  rwa [origin] at h

#print axioms local_pull
#print axioms local_test
end Diameter.EndCheck.Polar
