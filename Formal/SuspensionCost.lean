import Formal.AngularComparison
import Formal.AngularCorrespondence

/-! # The polar length formula for the spherical suspension -/
noncomputable section
open Real Set Filter Topology
open scoped RealInnerProductSpace ContDiff
namespace Diameter.Suspension
open MarkedDouble AngularProof BandLimit

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Arc (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  θ : ℝ → ℝ
  Y : ℝ → E
  thetaC : ContDiff ℝ 1 θ
  labelC : ContDiff ℝ 1 Y
  inside : ∀ t, θ t ∈ Ioo 0 π
  unit : ∀ t, ‖Y t‖ = 1

def atAngle (a : Arc E) (t : ℝ) : Double E π :=
  collapse π (⟨a.θ t,(a.inside t).1.le,(a.inside t).2.le⟩,⟨a.Y t,mem_sphere_zero_iff_norm.mpr (a.unit t)⟩)

def InBand (a : Arc E) (γ : ℝ) := ∀ t ∈ Icc (0:ℝ) 1, a.θ t ∈ band γ

def trace (a : Arc E) : Trace where
  θ := a.θ
  u := deriv a.θ
  v := fun t => ‖deriv a.Y t‖
  θcont := a.thetaC.continuous
  ucont := a.thetaC.continuous_deriv le_rfl
  vcont := (a.labelC.continuous_deriv le_rfl).norm

def cost (c : ℝ) (a : Arc E) := (trace a).length 1 (link c)
def trial (b : Schedule) (a : Arc E) :=
  (trace a).length (1/b.k) (radius b.c b.k b.scale)

def north (x y : Double E π) := level x + level y
def south (x y : Double E π) := (π - level x) + (π - level y)

def costs (c : ℝ) (x y : Double E π) : Set ℝ :=
  {r | r = north x y ∨ r = south x y ∨
    ∃ a : Arc E, atAngle a 0 = x ∧ atAngle a 1 = y ∧ r = cost c a}

def D (c : ℝ) (x y : Double E π) := sInf (costs c x y)

end Diameter.Suspension
