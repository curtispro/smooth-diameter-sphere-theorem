import Formal.ONeill
import Formal.North
import Formal.Graph
import Formal.Southern

/-!
Uniform parameter order and two source estimates passed through the
horizontal O'Neill identity. Explicit geometric inputs remain: the data
of basic lifts, and the formula or estimate for the total-space numerator.
-/
open Filter Topology
noncomputable section
namespace Diameter.Quotient
open North Southern
variable {B T P : Type*} [AddCommGroup B] [AddCommGroup T]

/-- Choose the Hessian amplitude first, the northern scale second and the
fiber scale last. Neither the length ℓ nor the error constants D and ρ
at a fixed amplitude need to obey any upper bound uniform in A. -/
theorem simultaneous (C : ℝ) {m J : ℝ} (hm : 0 < m) (hJ : 0 ≤ J) :
    ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ δ < m/2 ∧ δ^3 ≤ 1/(128*A*m*(1+J)) ∧
    ∀ (ℓ D : ℝ) (ρ : ℝ → ℝ), 0 < ℓ → Tendsto ρ (𝓝[>] 0) (𝓝 0) →
    ∀ cap : ℝ, 0 < cap →
    ∃ ε : ℝ, 0 < ε ∧ ε < cap ∧ ε < 1 ∧ ε*A < 1 ∧ ε*A*m*ℓ < 1 ∧
      ∀ H M W Q : ℝ, H^2+M^2+W^2 = 1 →
        estimate C D (A*(1/2)/2) (ρ ε) ε H M W ≤ Q → 0 < Q := by
  obtain ⟨A,hA,hL⟩ := choose_amplitude C (by norm_num : (0:ℝ) < 1/2)
  obtain ⟨δ,hδ,hδm,hsm⟩ := choose_delta hA hm hJ
  refine ⟨A,δ,hA,hδ,hδm,hsm,?_⟩
  intro ℓ D ρ hℓ hρ cap hc
  obtain ⟨s,hs,hsu⟩ := (nhdsGT_basis (0:ℝ)).eventually_iff.mp (uniform (D:=D) hL hρ)
  obtain ⟨ε,he,hc',he1,hA1,hℓ1⟩ := choose_epsilon (lt_min hc hs) hA hm hℓ
  exact ⟨ε,he,(lt_min_iff.mp hc').1,he1,hA1,hℓ1,hsu ⟨he,(lt_min_iff.mp hc').2⟩⟩

theorem south (g : ONeill.BasicLifts B T P) {C D L : ℝ} (hL : C^2+C+2 ≤ L)
    {ρ : ℝ → ℝ} (hρ : Tendsto ρ (𝓝[>] 0) (𝓝 0)) :
    ∀ᶠ e : ℝ in 𝓝[>] 0, ∀ (X Y : B) (p : P) (H M W : ℝ),
      H^2 + M^2 + W^2 = 1 →
      estimate C D L (ρ e) e H M W ≤ g.totalNumerator X Y p →
      0 < g.baseNumerator X Y p := by
  filter_upwards [uniform (D:=D) hL hρ] with e h X Y p H M W unit lower
  exact g.positive X Y p (h H M W _ unit lower)

/-- The northern result combines: the cut-off test, the infinitesimal
action bound, the linear graph estimates, and the O'Neill correction. -/
theorem north (g : ONeill.BasicLifts B T P) (X Y : B) (p : P)
    {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (G : E →ₗ[ℝ] V) (K : V →ₗ[ℝ] E)
    {a b : ℝ} {x y : E}
    (h₁ : a ≠ 0 ∨ x ≠ 0) (h₂ : ∀ c : ℝ, b ≠ c*a ∨ y ≠ c • x)
    {A m C δ ℓ ε F r I z z' : ℝ}
    (hA : 0 < A) (hm : 0 < m) (hm1 : m ≤ 1) (hC : 0 ≤ C) (hδ : 0 < δ)
    (hsmall : δ ^ 3 ≤ 1 / (128 * A * m * (1 + C)))
    (he : 0 < ε) (h1 : ε < 1) (heA : ε * A < 1) (hlen : ε * A * m * ℓ < 1)
    (hF : 0 < F) (hI : 0 ≤ I) (hI' : I ≤ ℓ)
    (hr : r = rim ε A - speed ε A m * I) (hz : 0 ≤ z) (hz' : z ≤ 1)
    (hsupp : z' = 0 ∨ (F ≤ δ / 2 ∧ z' ≤ C))
    (hK : ∀ u, ‖K u‖ ≤ 2*‖u‖)
    (orth : ∀ v u, F*inner ℝ v (K u) + r*inner ℝ (G v) u = 0)
    (formula : let v := slope δ F
               let w := speed ε A m * z
               let q := speed ε A m / δ * z'
               g.totalNumerator X Y p =
               radial δ F * ‖a • y - b • x‖^2 - q/r * ‖a • G y - b • G x‖^2 +
               (1-v^2)/F^2 * Graph.area x y + (1-w^2)/r^2 * Graph.area (G x) (G y)
               - v*w/(F*r) * Graph.mixed x y (G x) (G y)) :
    0 < g.baseNumerator X Y p := by
  obtain ⟨hr0,hrad,hang,hs⟩ := north_test hA hm hm1 hC hδ hsmall he h1 heA hlen
    hF hI hI' hr hz hz' hsupp
  have hb := Graph.graph_bound G K hF hr0 hK orth
  have hF₂ : -(-(F * radial δ F))/F = radial δ F := by
    rw [neg_neg,mul_div_cancel_left₀ _ hF.ne']
  apply g.positive
  dsimp only at formula
  rw [formula]
  have h := Graph.numerator G hF hr0 hb (F₂ := -(F * radial δ F))
    (r₂ := speed ε A m / δ * z') (by rw [hF₂]; exact hrad) hang hs h₁ h₂
  rw [hF₂] at h
  exact h

#print axioms simultaneous
#print axioms north
#print axioms south
end Diameter.Quotient
