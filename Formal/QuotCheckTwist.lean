import Formal.QuotCheckProjection
import Formal.TwistTotal

/-!
# Curvature of the compressed quaternionic quotient in a source chart

All local tests refer to the actual metric of the compressed path.
In the product region the inputs are metric identities on a germ,
velocities at its centre and the loss inequalities of the profiles.
The proof produces a target chart, proves the submersion, computes its
kernel on infinitesimal orbits and transfers the curvature result to
every normalized test in the definition of a metric path.
-/
noncomputable section
open Filter Topology Module
open scoped RealInnerProductSpace ContDiff Quaternion
namespace Diameter.QuotCheck
open TwistMark TwistMetric Differential
open DoubleWarp (Triple)
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4000

variable {V T E : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [FiniteDimensional ℝ V] {b : Base} {u : ℝ}

section General
variable {p : T} {x : T → Space} {v : T → ℍ} {y : V → Space} {F : T → V}

theorem Source.submersion (a : Source x v p) (c : Target x v p y F)
    (hi : b.Invariant) (u : ℝ) : Submersion F (b.total u x v) (tensorCoord (b.tensor u) y) p :=
  b.submersion u hi a.dim a.dx a.dv c.smooth c.proj a.hx a.hv c.unit c.comm a.inj c.inj

theorem Source.test (a : Source x v p) (hi : b.Invariant) (hd : finrank ℝ V = 6)
    (hk : ∀ (y : V → Space) (F : T → V), Target x v p y F →
      Submersion F (b.total u x v) (tensorCoord (b.tensor u) y) p →
      ∀ X Y, 0 < gram (tensorCoord (b.tensor u) y) (F p) X Y →
        0 < sec (tensorCoord (b.tensor u) y) (F p) X Y) :
    PointTest V (b.tensor u) (x p) := by
  haveI : Nontrivial V := finrank_pos_iff.mp (by omega : 0 < finrank ℝ V)
  obtain ⟨y,F,c⟩ := a.target hd
  have e := a.submersion c hi u
  have h := chart_test (V := V) rfl (by rw [real_dimension,hd]) c.smooth.self_of_nhds
    c.unit e.base (hk y F c e)
  rwa [c.center] at h

theorem Source.positive (a : Source x v p) (hi : b.Invariant) (hd : finrank ℝ V = 6)
    (hk : ∀ X Y, 0 < gram (b.total u x v) p X Y → 0 < num (b.total u x v) p X Y) :
    PointTest V (b.tensor u) (x p) :=
  a.test hi hd fun _ _ _ e => e.positive hk

end General

variable {f r : ℝ → ℝ} {s : ℝ} {x : Triple E Lie → Space} {v : Triple E Lie → ℍ}

structure ProductChart (b : Base) (u : ℝ) (f r : ℝ → ℝ) (s : ℝ)
    (x : Triple E Lie → Space) (v : Triple E Lie → ℍ) (K : Lie →L[ℝ] E) : Prop where
  source : Source x v (s,0,0)
  coeff : ∀ᶠ q in 𝓝 ((s,0,0) : Triple E Lie), ∀ U W, b.total u x v q U W =
    DoubleWarp.metric f r (f s) (r s) q U W
  bound : ∀ w, ‖K w‖ ≤ 2 * ‖w‖
  sphere_velocity : ∀ w, fderiv ℝ x (s,0,0) (0,f s • K w,r s • w) =
    infinitesimal (x (s,0,0)) w
  group_velocity : ∀ w : Lie, fderiv ℝ v (s,0,0) (0,f s • K w,r s • w) = w.val

variable {K : Lie →L[ℝ] E}

theorem ProductChart.test (c : ProductChart b u f r s x v K)
    (hi : b.Invariant) (hd : finrank ℝ V = 6)
    (hf : ContDiff ℝ ∞ f) (hr : ContDiff ℝ ∞ r) (loss : North.LossAt f r s) :
    PointTest V (b.tensor u) (x (s,0,0)) := by
  obtain ⟨hF,hR,rad,ang,hs⟩ := loss
  obtain ⟨dF,dF'⟩ := contDiff_infty_iff_deriv.mp hf
  obtain ⟨dr,dr'⟩ := contDiff_infty_iff_deriv.mp hr
  apply c.source.test hi hd
  intro y F t e
  apply product_positive e c.coeff hF hR dF dr ((contDiff_infty_iff_deriv.mp dF').1 s)
    ((contDiff_infty_iff_deriv.mp dr').1 s) rad ang hs K c.bound
  exact fun w => c.source.kernel t _ w (c.sphere_velocity w) (c.group_velocity w)

theorem ProductChart.good (c : ProductChart b u f r s x v K)
    (hi : b.Invariant) (hd : finrank ℝ V = 6) {L ε A : ℝ}
    (g : Splice.Good L ε A f r) (hs : s ∈ Set.Ioo 0 L) :
    PointTest V (b.tensor u) (x (s,0,0)) :=
  c.test hi hd g.smoothF g.smoothW (g.loss s hs)

#print axioms Source.positive
#print axioms ProductChart.good
end Diameter.QuotCheck
