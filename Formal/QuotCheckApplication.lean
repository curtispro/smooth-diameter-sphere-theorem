import Formal.QuotCheckMetric
import Formal.Cometric

/-!
# The two projections and the product region

At the section of the second projection the tangent spaces are identified
with split coordinates (X,Z), where Z accounts for the connection.
The rank of I+KA can drop. The first projection simply forgets Z.
-/
noncomputable section
open Filter Topology
open scoped RealInnerProductSpace ContDiff
namespace Diameter.QuotCheck
open SliceChart (Form)
variable {E V B T : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup T] [NormedSpace ℝ T]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [FiniteDimensional ℝ B]
  [FiniteDimensional ℝ T]

section SectionPoint
variable {g : T → Form T} {h : B → Form B} {P : T → B} {p : T}

/-- Verify a cometric on all covectors by testing a family of vectors
realizing the inner-product duality with the projection. -/
theorem via_lift (a : MetricAt g p) (b : MetricAt h (P p))
    (aux : ∀ X, ∃ U, fderiv ℝ P p U = X ∧
      ∀ W, g p U W = h (P p) X (fderiv ℝ P p W)) : CoMetricAt P g h p := by
  intro ν
  obtain ⟨U,hU,hb⟩ := aux ((h (P p)).inverse ν)
  have he : (g p).inverse (ν.comp (fderiv ℝ P p)) = U := by
    apply a.invertible.inverse_apply_eq.mpr
    ext W
    rw [hb, ContinuousLinearMap.comp_apply,
      show h (P p) ((h (P p)).inverse ν) = ν from (b.invertible.inverse_apply_eq.mp rfl).symm]
  rw [he, hU]

variable {r : ℝ}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
theorem first_projection (a : MetricAt g p) (b : MetricAt h (P p))
    (u : T ≃ₗ[ℝ] E × V) (v : B ≃ₗ[ℝ] E)
    (ht : ∀ U W, g p U W = Cometric.total r (u U) (u W))
    (hb : ∀ X Y, h (P p) X Y = ⟪v X,v Y⟫)
    (hp : ∀ U, v (fderiv ℝ P p U) = (u U).1) : CoMetricAt P g h p := by
  apply via_lift a b
  intro X
  refine ⟨u.symm (v X,0), v.injective ?_, ?_⟩
  · rw [hp,u.apply_symm_apply]
  · intro W
    rw [ht,hb,hp,u.apply_symm_apply]
    simp [Cometric.total]

theorem second_projection (a : MetricAt g p) (b : MetricAt h (P p))
    (u : T ≃ₗ[ℝ] E × V) (v : B ≃ₗ[ℝ] E) (K : V →L[ℝ] E) (A : E →L[ℝ] V) (hr : 0 < r)
    (ht : ∀ U W, g p U W = Cometric.total r (u U) (u W))
    (hb : ∀ X Y, h (P p) X Y = ⟪Cometric.metric K A r (v X),v Y⟫)
    (hp : ∀ U, v (fderiv ℝ P p U) = Cometric.projection K A (u U)) :
    CoMetricAt P g h p := by
  apply via_lift a b
  intro X
  refine ⟨u.symm (Cometric.lift K A r (v X)), v.injective ?_, ?_⟩
  · rw [hp,u.apply_symm_apply,Cometric.projection_lift K A hr]
  · intro W
    rw [ht,hb,hp,u.apply_symm_apply,Cometric.lift_pairing K A hr]

end SectionPoint

open DoubleWarp (Triple)

theorem product_positive
    {P : Triple E V → B} {g : Triple E V → Form (Triple E V)} {h : B → Form B}
    {F r : ℝ → ℝ} {s : ℝ} (e : Submersion P g h (s,0,0))
    (coeff : ∀ᶠ q in 𝓝 ((s,0,0) : Triple E V), ∀ Y Z,
      g q Y Z = DoubleWarp.metric F r (F s) (r s) q Y Z)
    (hF : 0 < F s) (hr : 0 < r s)
    (dF : Differentiable ℝ F) (dr : Differentiable ℝ r)
    (df' : DifferentiableAt ℝ (deriv F) s) (dr' : DifferentiableAt ℝ (deriv r) s)
    (rad : 4 * F s ^ 2 * max (deriv (deriv r) s) 0 / r s ^ 3 < -deriv (deriv F) s / F s)
    (ang : 8 * F s * max (deriv F s * deriv r s) 0 / r s ^ 3 <
      (1 - (deriv F s) ^ 2) / F s ^ 2)
    (hs : |deriv r s| < 1) (K : V →L[ℝ] E) (hK : ∀ w, ‖K w‖ ≤ 2 * ‖w‖)
    (ha : ∀ w : V, fderiv ℝ P (s,0,0) (0, F s • K w, r s • w) = 0)
    (X Y : B) (hg : 0 < gram h (P (s,0,0)) X Y) : 0 < sec h (P (s,0,0)) X Y :=
  Product.quotient_positive e.regular coeff hF hr dF dr df' dr' rad ang hs K hK ha X Y hg

#print axioms first_projection
#print axioms second_projection
#print axioms product_positive
end Diameter.QuotCheck
