import Formal.OneProfile
import Formal.Openness
import Formal.Assembly
import Formal.InverseProfile
import Formal.SouthPlane

/-!
# Joint choices for the two constructions

The two theorems leave geometric hypotheses visible. The first asks for
the ten curvature component estimates in the southern splitting. The
second asks for the compact angular band's coordinate curvature data.
Neither postulates an exotic manifold or a solution to the problem.
-/
noncomputable section
open Real Filter Topology
open scoped RealInnerProductSpace
namespace Diameter.Parameters

open FourFrame North

theorem northern_and_southern (C : ℝ) {m : ℝ} (hm : 0 < m) (hm1 : m ≤ 1) :
    ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ δ < m/2 ∧ 0 < North.length δ m ∧
    ∀ D b : ℝ, 0 < b → ∃ ε : ℝ, 0 < ε ∧ ε < b ∧ ε < 1/4 ∧ ε*A < 1/4 ∧
      (∀ s ∈ Set.Ioc (0 : ℝ) (North.length δ m),
        LossAt (profile δ) (fiberRadius δ ε A m) s) ∧
      (∀ v : ℝ, -(1/2) ≤ v → v ≤ slope δ m →
        8*m*max (v * speed ε A m) 0 / rim ε A ^ 3 < (1-v^2)/m^2) ∧
      ∀ {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        [NormedAddCommGroup V] [InnerProductSpace ℝ V],
        ∀ R : Curv (E × V), Symm R → SouthPlane.Entries R C D (A/4-ε*A^2/4) ε →
        ∀ (x y : E) (u v : V), ‖x‖^2+‖u‖^2 = 1 → ‖y‖^2+‖v‖^2 = 1 →
          ⟪x,y⟫ + ⟪u,v⟫ = 0 → 0 < sectionQ R (x,u) (y,v) := by
  obtain ⟨A,hA,hc⟩ := SouthPlane.choices C
  obtain ⟨δ,hd,hd',hl,hn⟩ := choose_north hA hm hm1
  refine ⟨A,δ,hA,hd,hd',hl,?_⟩
  intro D b hb
  obtain ⟨q,hq,hs⟩ := (nhdsGT_basis (0:ℝ)).eventually_iff.mp (hc D)
  obtain ⟨e,he,heu,he1,_,_,_,_,_,hn',hj⟩ := hn _ (lt_min hb hq)
  obtain ⟨heb,heq⟩ := lt_min_iff.mp heu
  obtain ⟨_,hp,hA',_,hc',hd'',hL⟩ := hs ⟨he,heq⟩
  refine ⟨e,he,heb,hp,hA',hn',hj,?_⟩
  intro E V _ _ _ _ R sym hr x y u v hx hy ho
  exact SouthPlane.all_frames he he1.le (by rw [mul_comm]; exact hc') hd'' hL
    R sym hr x y u v hx hy ho

open Blend Sine
variable {X : Type*} [TopologicalSpace X] {S : Set X} {n : ℕ}

/-- Both tests and the equatorial separation hold at the same scale.
K is the sectional expression of the *unscaled* annulus. -/
def Works (K : (ℝ × ℝ) × X → ℝ) (S : Set X) (T c k a : ℝ) : Prop :=
  0 < a ∧ k*a*T < 1 ∧
  (∀ s : ℝ, 0 < s → s < π/k → test (F c) k a s) ∧
  (∀ x ∈ S, 1 < K ((c,k*a),x)/a^2) ∧
  w (F c) k a 0 = 0 ∧ deriv (w (F c) k a) 0 = 1 ∧
  w (F c) k a (π/k) = 0 ∧ deriv (w (F c) k a) (π/k) = -1

private theorem scale {b k T : ℝ} (hb : 0 < b) (hk : 1 < k) (ht : 0 < T) :
    ∃ a : ℝ, 0 < a ∧ a < b ∧ k*a*T < 1 := by
  have hk0 : 0 < k := by linarith
  obtain ⟨a,ha,ha'⟩ := exists_between (lt_min hb (show 0 < 1/(k*T) by positivity))
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp ha'
  exact ⟨a,ha,h₁,by linarith only [(lt_div_iff₀ (mul_pos hk0 ht)).mp h₂]⟩

theorem counterexample_parameters (hS : IsCompact S) (K : (ℝ × ℝ) × X → ℝ)
    (hc : ∀ x ∈ S, Openness.LocalAt n K x)
    (hp : ∀ x ∈ S, 0 < K ((0,0),x)) {T : ℝ} (ht : 0 < T) :
    π/2 < π/(3/2) ∧ ∀ b : ℝ, 0 < b → ∃ a : ℝ, a < b ∧ Works K S T 0 (3/2) a := by
  obtain ⟨_,d,_,hd,h⟩ := Openness.scaled_positive_of_local hS K hc hp
  refine ⟨by linarith [pi_pos],?_⟩
  intro b hb
  obtain ⟨a,ha,ha',hs⟩ := scale (lt_min hb hd) (by norm_num : (1:ℝ)<3/2) ht
  have hh := h 0 (3/2) a (by simpa) (by norm_num) (by norm_num) ha (lt_min_iff.mp ha').2
  obtain ⟨_,h1,h2,h3,h4,_⟩ := OneProfile.ends 0 (by norm_num : (0:ℝ)<3/2) ha
  exact ⟨a,(lt_min_iff.mp ha').1,ha,hs,(fun _ => OneProfile.fixed le_rfl zero_lt_one ha),
    fun x hx => (hh x hx).2,h1,h2,h3,h4⟩

/-- One fixed positive limiting angular scale c works for *every* target
length and arbitrarily small a. No lower bound uniform in k is assumed. -/
theorem common_link (hS : IsCompact S) (K : (ℝ × ℝ) × X → ℝ)
    (hc : ∀ x ∈ S, Openness.LocalAt n K x)
    (hp : ∀ x ∈ S, 0 < K ((0,0),x)) {T : ℝ} (ht : 0 < T) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ η b : ℝ, 0 < η → 0 < b →
    ∃ k a : ℝ, 1 < k ∧ k < 2 ∧ π-η < π/k ∧ π/k < π ∧ a < b ∧ Works K S T c k a := by
  obtain ⟨_,d,_,hd,h⟩ := Openness.scaled_positive_of_local hS K hc hp
  obtain ⟨c,hc0,hc1⟩ := exists_between (lt_min zero_lt_one hd)
  obtain ⟨hc',hcd⟩ := lt_min_iff.mp hc1
  refine ⟨c,hc0,hc',?_⟩
  intro η b he hb
  obtain ⟨k,hk,hk',hl,hu⟩ := choose_k he
  obtain ⟨t,ht0,hp'⟩ := OneProfile.small hc0 hc' hk
  obtain ⟨a,ha,ha',hs⟩ := scale (lt_min hb (lt_min hd ht0)) hk ht
  obtain ⟨hab,hat⟩ := lt_min_iff.mp ha'
  obtain ⟨had,hat'⟩ := lt_min_iff.mp hat
  have hh := h c k a (by rwa [abs_of_pos hc0]) hk.le hk'.le ha had
  obtain ⟨_,h1,h2,h3,h4,_⟩ := OneProfile.ends c (by linarith : 0 < k) ha
  exact ⟨k,a,hk,hk',hl,hu,hab,ha,hs,hp' a ha hat',fun x hx => (hh x hx).2,h1,h2,h3,h4⟩

#print axioms northern_and_southern
#print axioms counterexample_parameters
#print axioms common_link
end Diameter.Parameters
