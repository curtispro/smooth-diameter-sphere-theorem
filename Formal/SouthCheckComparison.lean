import Formal.SouthCheckCoordinate
import Formal.SouthCheckJet

/-! Identification of the curvature from orthonormal-frame bracket
derivatives with the coordinate curvature of the chart metric. -/
noncomputable section
open Filter Topology
open scoped ContDiff
set_option maxHeartbeats 1300000
namespace Diameter.SouthCheck.Coordinate
open QuotCheck CapKoszul
open SliceChart (Form)
variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]
local notation "T" => E × V

structure Realizes (P : Fields E V) (e A : ℝ)
    (G : T → Form T) (F : T → T → T) : Prop where
  hm : MetricNear G 0
  hr : ∀ᶠ p in 𝓝 0, Regular F p
  hp : ∀ᶠ p in 𝓝 0, ∀ x y, G p (F x p) (F y p) = pair x y
  onto : Function.Surjective (fun x => F x 0)
  at_zero : ∀ x y, lie F 0 x y = F (P.b e A x y) 0
  dh : ∀ a, ∃ c : ℝ → T, c 0 = 0 ∧ HasDerivAt c (F a 0) 0 ∧ ∀ x y w,
    HasDerivAt (fun t => bracket G F (c t) x y w) (P.db e A a x y w) 0

namespace Realizes
variable {P : Fields E V} {e A : ℝ}
    {G : E × V → Form (E × V)} {F : E × V → E × V → E × V}
    (h : Realizes P e A G F)
include h

theorem nearby : ∀ᶠ p in 𝓝 0, ∀ x y z, scalar G F p x y z =
    (bracket G F p x y z - bracket G F p y z x + bracket G F p z x y)/2 := by
  filter_upwards [eventually_eventually_nhds.mpr h.hm, h.hr,
    eventually_eventually_nhds.mpr h.hp] with q hq hr hc
  apply koszul hq hr
  intro y z
  filter_upwards [hc] with p hp
  rw [hp,hc.self_of_nhds]

theorem tested (x y z : T) :
    G 0 (conn G F 0 x y) (F z 0) = pair (P.G e A x y) z := by
  change scalar G F 0 x y z = _
  rw [h.nearby.self_of_nhds]
  simp only [bracket,h.at_zero,h.hp.self_of_nhds]
  linarith only [P.koszul e A x y z]

theorem vec (x y : T) : conn G F 0 x y = F (P.G e A x y) 0 := by
  by_contra hn
  have hp := h.hm.self_of_nhds.pos _ (sub_ne_zero.mpr hn)
  obtain ⟨w,hw⟩ := h.onto (conn G F 0 x y - F (P.G e A x y) 0)
  have he : G 0 (conn G F 0 x y - F (P.G e A x y) 0) (F w 0) = 0 := by
    rw [map_sub,ContinuousLinearMap.sub_apply,h.tested,h.hp.self_of_nhds,sub_self]
  change F w 0 = _ at hw
  rw [hw] at he
  exact hp.ne' he

theorem deriv (a x y z : T) :
    fderiv ℝ (fun p => scalar G F p x y z) 0 (F a 0) = dG (P.frame e A) a x y z := by
  obtain ⟨c,h0,hc,hb⟩ := h.dh a
  have H := (((hb x y z).fun_sub (hb y z x)).fun_add (hb z x y)).div_const 2
  have hc' : Tendsto c (𝓝 0) (𝓝 0) := h0 ▸ hc.continuousAt
  have hs : HasDerivAt (fun t => scalar G F (c t) x y z) (dG (P.frame e A) a x y z) 0 := by
    apply H.congr_of_eventuallyEq
    filter_upwards [hc'.eventually h.nearby] with t ht
    exact ht x y z
  have hD : DifferentiableAt ℝ (fun p => scalar G F p x y z) 0 :=
    ((h.hm.self_of_nhds.smooth.differentiableAt (by simp)).clm_apply
      (conn_diff h.hm h.hr.self_of_nhds x y)).clm_apply
        ((h.hr.self_of_nhds z).differentiableAt (by simp))
  exact (hD.hasFDerivAt.comp_hasDerivAt_of_eq 0 hc h0.symm).unique hs

theorem equal (x y : T) :
    num G 0 (F x 0) (F y 0) = curv (P.frame e A) x y x y := by
  rw [num,riemann h.hm h.hr.self_of_nhds,h.deriv,h.deriv,h.at_zero]
  change _ - _ - (_ - _) - G 0 (conn G F 0 (P.b e A x y) y) (F x 0) = _
  simp only [h.vec,h.hp.self_of_nhds]
  rfl

#print axioms equal
end Realizes
end Diameter.SouthCheck.Coordinate
