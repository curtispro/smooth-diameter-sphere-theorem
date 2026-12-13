import Formal.AngularKoszul
import Formal.RoundCheckTransition

/-!
# From the orthographic curvature condition to the intrinsic chart test

At each arbitrary normalized chart, choose a canonical angular chart at
its centre, pull its coefficients back by the actual transition and
apply curvature naturality. Both terminal metrics have their chart
positivity verified without imposing any curvature input.
-/

set_option maxHeartbeats 1300000
noncomputable section
open Real Filter Topology Set Module
open scoped RealInnerProductSpace ContDiff
namespace Diameter.RoundCheck
open MarkedDouble PathConstants CoveredPath AngularProof MetricPath

variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]
  {m : Mark E} {g : Angular m} {u : ℝ}

/-- Arbitrary normalized charts, with arbitrary inert time extension.
Only the positivity hypothesis for actual orthographic charts is needed. -/
theorem curved [Nontrivial V] (hd : finrank ℝ E = finrank ℝ V + 1)
    (hp : Positive g V) (hu : u ∈ Icc (0:ℝ) 1) :
    Curved V (g.h u) := by
  intro φ hφ t G he hn C B hr X Y hXY
  let p : SpherePath E := (⟨u,hu⟩,⟨φ 0,mem_sphere_zero_iff_norm.mpr hφ.2.self_of_nhds⟩)
  obtain ⟨i,hi,P,_,hk,hP⟩ := frame_exists g hd p
  obtain ⟨F,h0,hf,hpull⟩ := transition (g := g) (p := p) hφ he rfl i P hk hP
  let w : Pair E V := (position p,i)
  have hy : ‖w.1‖ = 1 := by simp [w,position]
  have hnorm : ∀ U T, H g w (p.1.val,0) U T = ⟪U,T⟫ := normal_H g w p.1.val hi.2
  have hreg := regular (smooth_H_fixed g w hy p.1.val) (symmetric_H g w hy hi.1 p.1.val) hnorm
  exact transfer hr hreg hn hnorm h0 hf hpull (hp p i hi.1 hi.2) X Y hXY

/-- The round metric meets the full coordinate test without an imported
statement about its Riemann tensor. -/
theorem round_curved (hd : finrank ℝ E = finrank ℝ V + 1) :
    Curved V (MetricPath.round (E := E)) := by
  intro φ hφ t G he hn C B hr X Y hXY
  have hp : Pull G t φ 0 := by
    unfold Pull
    filter_upwards [he] with q hq U W
    rw [hq]
    rfl
  have hx : ‖X‖ = 1 := hXY.1 0
  have hy : ‖Y‖ = 1 := hXY.1 1
  have hxy : ⟪X,Y⟫ = 0 := hXY.2 (show (0:Fin 2) ≠ 1 by decide)
  rw [RoundCheck.round hd hr hφ.1 hφ.2 hp hn,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,
    hx,hy,hxy,zero_mul,sub_zero,one_pow,one_mul]
  exact zero_lt_one

theorem round_admissible (hd : finrank ℝ E = finrank ℝ V + 1) :
    Admissible V (MetricPath.round (E := E)) := by
  refine ⟨?_,?_,round_curved hd⟩
  · intro x X hx ht hne
    change 0 < ⟪X,X⟫
    rw [real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hne)
  · intro x X Y hx hX hY
    exact real_inner_comm Y X

#print axioms curved
#print axioms round_curved
#print axioms round_admissible
end Diameter.RoundCheck
