import Formal.SouthCheckQuaternion
import Formal.SouthCheckJet

/-! Compact family for the compressed gauge. The index includes
the frame and the gradient. Taking a closed ball of these variables
contains every normalized chart on the round cap. -/
open scoped Quaternion RealInnerProductSpace ContDiff
open Filter Topology Set
noncomputable section
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 80000
namespace Diameter.SouthCheck
open ContinuousLinearMap Compression Blakers

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def cap : Set Ambient := {x | x ∈ sphere ∧ -x.2.re ∈ Icc (1/2 : ℝ) 1}

theorem cap_compact : IsCompact cap := by
  have hc : IsClosed cap := by
    unfold cap sphere
    change IsClosed ({x : Ambient | x.1.re = 0} ∩ {x : Ambient | ‖x.1‖^2 + ‖x.2‖^2 = 1} ∩
      (fun x : Ambient => -x.2.re) ⁻¹' Icc (1/2 : ℝ) 1)
    exact ((isClosed_eq (Quaternion.continuous_re.comp continuous_fst) continuous_const).inter
      (isClosed_eq (by fun_prop) continuous_const)).inter (isClosed_Icc.preimage (Quaternion.continuous_re.comp continuous_snd).neg)
  apply (isCompact_closedBall (0:Ambient) 1).of_isClosed_subset hc
  intro z hz
  rw [mem_closedBall_zero_iff, Prod.norm_def,max_le_iff]
  have h := hz.1.2
  constructor <;> nlinarith [sq_nonneg ‖z.1‖,sq_nonneg ‖z.2‖]

abbrev Params (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  ℝ × Ambient × (E →L[ℝ] Ambient) × E

def values : Set (Params E) :=
  Icc (0 : ℝ) 1 ×ˢ cap ×ˢ Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1

theorem compact_values [FiniteDimensional ℝ E] : IsCompact (values (E := E)) := by
  letI := FiniteDimensional.proper ℝ (E →L[ℝ] Ambient)
  exact isCompact_Icc.prod (cap_compact.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)))

def normal (s : Params E) (u : E) : Ambient :=
  Real.sqrt (1-⟪u,u⟫) • s.2.1 + s.2.2.1 u

theorem normal_zero (s : Params E) : normal s 0 = s.2.1 := by simp [normal]

def potential (a : ℝ) (s : Params E) (u : E) : E →L[ℝ] Vertical :=
  s.1 • project.comp ((Differential.A a 1 (normal s u)).comp (fderiv ℝ (normal s) u))

theorem chart_smooth (s : Params E) :
    ContDiffAt ℝ ∞ (Function.uncurry (normal (E:=E))) (s,0) := by
  unfold Function.uncurry normal
  refine ContDiffAt.add (ContDiffAt.smul ?_ ?_) ?_
  · exact (contDiffAt_const.sub (contDiffAt_snd.inner ℝ contDiffAt_snd)).sqrt (by simp)
  · fun_prop
  · fun_prop

theorem family_derivative {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {B : Params E → E → G} {s : Params E}
    (hb : ContDiffAt ℝ ∞ (Function.uncurry B) (s,0)) :
    ContDiffAt ℝ ∞ (Function.uncurry (fun t => fderiv ℝ (B t))) (s,0) := by
  have h : ContDiffAt ℝ ∞
      (Function.uncurry (fun t : Params E × E => B t.1)) ((s,0),(0:E)) :=
    hb.comp ((s,0),0) ((contDiffAt_fst.fst).prodMk contDiffAt_snd)
  exact h.fderiv (g:=Prod.snd) contDiffAt_snd (by simp)

theorem potential_smooth {a : ℝ} (ha : 0 < a) (s : Params E) (hs : s ∈ values) :
    ContDiffAt ℝ ∞ (Function.uncurry (potential (E:=E) a)) (s,0) := by
  have hA := Differential.smooth_A ha (show (1:ℝ) ∈ Icc 0 1 by simp) hs.2.1.1
  rw [← normal_zero s] at hA
  have h := hA.comp (s,0) (chart_smooth s)
  exact (contDiffAt_fst.fst).smul (contDiffAt_const.clm_comp
    (h.clm_comp (family_derivative (chart_smooth s))))

