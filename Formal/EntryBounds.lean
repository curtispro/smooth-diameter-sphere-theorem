import Formal.SouthPlane
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Group.Bounded

/-!
# From connection curvature formulas to positivity on every southern plane

This file uses the pointwise convention J(a,b,c,d) = ⟨Riem(a,b)d,c⟩.
The metric on the direct sum uses the sum of the inner products. The vertical
input has already been identified isometrically with the reference Lie algebra.
The height is cos ρ and grad is its base gradient. No projected slot need be
nonzero. The assumptions on the curvature tensor are *equalities* for the five
blocks and the relevant Bianchi relation, with no bounds on curvature entries.
-/
open scoped RealInnerProductSpace
open Diameter.FourFrame Filter Topology
noncomputable section
namespace Diameter.EntryBounds
universe u v

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

structure Data (E V : Type*) where
  r : ℝ
  height : ℝ
  grad : E
  ω : E → E → V
  dω : E → E → E → V
  adj : E → V → E
  bracket : V → V → V

/-- Uniform bounds B on Ω and K on DΩ. The Riesz representative adj has
no bound among the hypotheses. We derive it from duality below. -/
structure Bounds (p : Data E V) (B K : ℝ) : Prop where
  B0 : 0 ≤ B
  K0 : 0 ≤ K
  lo : 1/2 ≤ p.height
  hi : p.height ≤ 1
  grad : ‖p.grad‖ ≤ 1
  alt : ∀ x, p.ω x x = 0
  curv : ∀ x y, ‖p.ω x y‖ ≤ B*‖x‖*‖y‖
  deriv : ∀ x y z, ‖p.dω x y z‖ ≤ K*‖x‖*‖y‖*‖z‖
  dual : ∀ x y u, ⟪p.adj x u,y⟫ = ⟪p.ω x y,u⟫
  bracket : ∀ u v, ‖p.bracket u v‖ ≤ 2*‖u‖*‖v‖

def theta (p : Data E V) (e A : ℝ) : E := (e*A/2) • p.grad

/-- Minus the base Hessian of r divided by r for the round height profile. -/
def negHess (p : Data E V) (e A : ℝ) (x y : E) :=
  e*A/2*p.height*⟪x,y⟫ - ⟪theta p e A,x⟫*⟪theta p e A,y⟫

/-- The two pure sectional formulas are only needed on orthogonal pairs.
The three mixed formulas are multilinear versions of the appendix, with
the last two slots reversed to follow FourFrame. -/
structure Components (R : Curv (E × V)) (p : Data E V) (e A : ℝ) : Prop where
  pos : 0 < p.r
  radius : p.r^2 = e*Real.exp (e*A*p.height)
  horiz : ∀ x y, ⟪x,y⟫ = 0 → sectionQ R (x,0) (y,0) =
    (‖x‖*‖y‖)^2 - 3*p.r^2/4*‖p.ω x y‖^2
  vert : ∀ u v, ⟪u,v⟫ = 0 → sectionQ R (0,u) (0,v) =
    (1/p.r^2-‖theta p e A‖^2)*(‖u‖*‖v‖)^2
  mixed : ∀ x y u v, R (x,0) (0,u) (y,0) (0,v) =
    ⟪u,v⟫ * negHess p e A x y + p.r^2/4*⟪p.adj x v,p.adj y u⟫ -
      1/4*⟪p.bracket u v,p.ω x y⟫
  oneV : ∀ x y z u, R (x,0) (y,0) (z,0) (0,u) =
    p.r/2*(⟪p.dω x y z,u⟫ - ⟪p.dω y x z,u⟫ +
      ⟪theta p e A,x⟫*⟪p.ω y z,u⟫ - ⟪theta p e A,y⟫*⟪p.ω x z,u⟫) -
    p.r*⟪theta p e A,z⟫*⟪p.ω x y,u⟫
  threeV : ∀ x u v w, R (x,0) (0,u) (0,v) (0,w) =
    p.r/2*(⟪u,w⟫*⟪theta p e A,p.adj x v⟫ - ⟪u,v⟫*⟪theta p e A,p.adj x w⟫)
  bianchi : ∀ x y u v, R (x,0) (y,0) (0,u) (0,v) =
    R (x,0) (0,u) (y,0) (0,v) - R (y,0) (0,u) (x,0) (0,v)

def C (B K : ℝ) := 2*(1+B+K+B^2)
def D (A B : ℝ) := A*B

variable {p : Data E V} {R : Curv (E × V)} {B K e A : ℝ}

theorem adj_bound (h : Bounds p B K) (x : E) (u : V) :
    ‖p.adj x u‖ ≤ B*‖x‖*‖u‖ := by
  have hb := h.B0
  rcases (norm_nonneg (p.adj x u)).eq_or_lt with hz | hp
  · rw [← hz]; positivity
  apply le_of_mul_le_mul_right _ hp
  calc
    _ = ⟪p.adj x u,p.adj x u⟫ := by rw [real_inner_self_eq_norm_sq, sq]
    _ = ⟪p.ω x (p.adj x u),u⟫ := h.dual _ _ _
    _ ≤ ‖p.ω x (p.adj x u)‖ * ‖u‖ := real_inner_le_norm _ _
    _ ≤ B*‖x‖*‖p.adj x u‖ * ‖u‖ := by gcongr; exact h.curv _ _
    _ = _ := by ring

structure Scale (p : Data E V) (e A : ℝ) : Prop where
  r : p.r/2 ≤ Real.sqrt e
  rsq : p.r^2 ≤ e*(4/3)
  unit : p.r^2 ≤ 1
  t : ‖theta p e A‖ ≤ e*A/2
  t1 : ‖theta p e A‖ ≤ 1
  vert : 1/(2*e) ≤ 1/p.r^2-‖theta p e A‖^2

theorem scale (h : Bounds p B K) (g : Components R p e A)
    (hA : 0 < A) (he : 0 < e) (he1 : e < 1/4) (heA : e*A < 1/4) :
    Scale p e A := by
  have ht : ‖theta p e A‖ ≤ e*A/2 := by
    rw [theta, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < e*A/2)]
    exact mul_le_of_le_one_right (by positivity) h.grad
  have ht1 : ‖theta p e A‖ ≤ 1 := by linarith only [ht,heA]
  have hexp : Real.exp (e*A*p.height) ≤ 4/3 := by
    have hm := mul_le_of_le_one_right (mul_pos he hA).le h.hi
    have hn := Real.add_one_le_exp (-(e*A*p.height))
    rw [Real.exp_neg] at hn
    have hk : 3/4 ≤ 1/Real.exp (e*A*p.height) := by
      rw [one_div]; linarith only [hm,heA,hn]
    linarith only [(le_div_iff₀ (Real.exp_pos _)).mp hk]
  have hr := g.pos
  have hs : p.r^2 ≤ e*(4/3) := by
    rw [g.radius]; exact mul_le_mul_of_nonneg_left hexp he.le
  refine ⟨Real.le_sqrt_of_sq_le (by nlinarith only [hs,he]),
    hs, by linarith only [hs,he1], ht, ht1, ?_⟩
  have hv : (3/4)/e ≤ 1/p.r^2 := by
    rw [div_le_div_iff₀ he (by positivity)]
    linarith only [hs]
  have he' : 1/(2*e) + 1 ≤ (3/4)/e := by
    field_simp
    linarith only [he1]
  have hs' := pow_le_pow_left₀ (norm_nonneg _) ht1 2
  linarith only [he',hs',hv]

/-- Simultaneous alternation, also when a projected direction vanishes. -/
theorem swap (s : Symm R) (a b c d : E × V) : R a b c d = R b a d c := by
  rw [s.first a, s.exchange b, s.first c d, s.exchange d c, neg_neg]

theorem horizontal (h : Bounds p B K) (g : Components R p e A)
    (hs : Scale p e A) (he : 0 < e) (x y : E) (ho : ⟪x,y⟫ = 0) :
    (1-C B K*e)*(‖x‖*‖y‖)^2 ≤ sectionQ R (x,0) (y,0) := by
  have hc : B^2 ≤ C B K := by
    unfold C; linarith only [h.B0,h.K0,sq_nonneg B]
  have ht : 3*p.r^2/4*‖p.ω x y‖^2 ≤ C B K*e*(‖x‖*‖y‖)^2 := by
    calc
      _ ≤ 3*(e*(4/3))/4*(B*‖x‖*‖y‖)^2 := by
        gcongr
        · exact hs.rsq
        · exact h.curv _ _
      _ = B^2*e*(‖x‖*‖y‖)^2 := by ring
      _ ≤ _ := by gcongr
  rw [g.horiz x y ho]
  linarith only [ht]

theorem hessian (h : Bounds p B K) (hs : Scale p e A)
    (hA : 0 < A) (he : 0 < e) (x : E) :
    e*(A/4-e*A^2/4)*‖x‖^2 ≤ negHess p e A x x := by
  have ht : |⟪theta p e A,x⟫| ≤ e*A/2*‖x‖ :=
    (abs_real_inner_le_norm _ _).trans (by gcongr; exact hs.t)
  have ht2 := pow_le_pow_left₀ (abs_nonneg _) ht 2
  rw [sq_abs] at ht2
  have hh := mul_le_mul_of_nonneg_right h.lo (show 0 ≤ e*A/2*‖x‖^2 by positivity)
  rw [negHess, real_inner_self_eq_norm_sq]
  linarith only [ht2,hh]

theorem diagonal (h : Bounds p B K) (g : Components R p e A)
    (hs : Scale p e A) (hA : 0 < A) (he : 0 < e) (x : E) (u : V) :
    e*(A/4-e*A^2/4)*(‖x‖*‖u‖)^2 ≤ sectionQ R (x,0) (0,u) := by
  rw [sectionQ, g.mixed, h.alt, inner_zero_right, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]
  have hp := mul_le_mul_of_nonneg_left (hessian h hs hA he x) (sq_nonneg ‖u‖)
  have hq : 0 ≤ p.r^2/4*‖p.adj x u‖^2 := by positivity
  linarith only [hp,hq]

/-- In the off-diagonal mixed term the entire Hessian disappears. The
factor 1/2 permits using the triangle inequality in Bianchi. -/
theorem mixed_bound (h : Bounds p B K) (g : Components R p e A)
    (hs : Scale p e A) (x y : E) (u v : V) (hu : ⟪u,v⟫ = 0) :
    |R (x,0) (0,u) (y,0) (0,v)| ≤ C B K/2*(‖x‖*‖y‖)*(‖u‖*‖v‖) := by
  have hb := h.B0
  have hp : |⟪p.adj x v,p.adj y u⟫| ≤ (B*‖x‖*‖v‖)*(B*‖y‖*‖u‖) :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (adj_bound h _ _) (adj_bound h _ _) (norm_nonneg _) (by positivity))
  have hq : |⟪p.bracket u v,p.ω x y⟫| ≤ (2*‖u‖*‖v‖)*(B*‖x‖*‖y‖) :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (h.bracket _ _) (h.curv _ _) (norm_nonneg _) (by positivity))
  have hc : B^2/4+B/2 ≤ C B K/2 := by
    unfold C; linarith only [hb,h.K0,sq_nonneg B]
  rw [g.mixed,hu,zero_mul,zero_add]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul (1/4 : ℝ),abs_of_nonneg (show 0 ≤ p.r^2/4 by positivity),
    abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/4)]
  calc
    _ ≤ 1/4*((B*‖x‖*‖v‖)*(B*‖y‖*‖u‖)) + 1/4*((2*‖u‖*‖v‖)*(B*‖x‖*‖y‖)) := by
      gcongr; exact hs.unit
    _ = (B^2/4+B/2)*(‖x‖*‖y‖)*(‖u‖*‖v‖) := by ring
    _ ≤ _ := by gcongr

theorem bianchi_bound (h : Bounds p B K) (g : Components R p e A)
    (hs : Scale p e A) (x y : E) (u v : V) (hu : ⟪u,v⟫ = 0) :
    |R (x,0) (y,0) (0,u) (0,v)| ≤ C B K*(‖x‖*‖y‖)*(‖u‖*‖v‖) := by
  rw [g.bianchi]
  apply (abs_sub _ _).trans
  exact (add_le_add (mixed_bound h g hs x y u v hu)
    (mixed_bound h g hs y x u v hu)).trans_eq (by ring)

private theorem d_bound (h : Bounds p B K) (x y z : E) (u : V) :
    |⟪p.dω x y z,u⟫| ≤ K*(‖x‖*‖y‖*‖z‖*‖u‖) := by
  refine (abs_real_inner_le_norm _ _).trans ?_
  exact (mul_le_mul_of_nonneg_right (h.deriv _ _ _) (norm_nonneg u)).trans_eq (by ring)

private theorem tω_bound (h : Bounds p B K) (hs : Scale p e A) (x y z : E) (u : V) :
    |⟪theta p e A,x⟫*⟪p.ω y z,u⟫| ≤ B*(‖x‖*‖y‖*‖z‖*‖u‖) := by
  rw [abs_mul]
  have h₁ := (abs_real_inner_le_norm (theta p e A) x).trans
    (mul_le_of_le_one_left (norm_nonneg x) hs.t1)
  have h₂ := (abs_real_inner_le_norm (p.ω y z) u).trans
    (mul_le_mul_of_nonneg_right (h.curv y z) (norm_nonneg u))
  exact (mul_le_mul h₁ h₂ (abs_nonneg _) (norm_nonneg _)).trans_eq (by ring)

/-- The bound holds even without a repeated horizontal slot, so skewness
of DΩ is not needed here. -/
theorem oneV_bound (h : Bounds p B K) (g : Components R p e A)
    (hs : Scale p e A) (x y z : E) (u : V) :
    |R (x,0) (y,0) (z,0) (0,u)| ≤ C B K*Real.sqrt e*(‖x‖*‖y‖*‖z‖*‖u‖) := by
  let P := ‖x‖*‖y‖*‖z‖*‖u‖
  have hP : 0 ≤ P := by unfold P; positivity
  have hb := h.B0
  have hk := h.K0
  have hr := g.pos
  have h₁ : |⟪p.dω x y z,u⟫ - ⟪p.dω y x z,u⟫ +
      ⟪theta p e A,x⟫*⟪p.ω y z,u⟫ - ⟪theta p e A,y⟫*⟪p.ω x z,u⟫| ≤
      (2*K+2*B)*P := by
    apply (abs_sub _ _).trans
    refine (add_le_add ((abs_add_le _ _).trans (add_le_add
      ((abs_sub _ _).trans (add_le_add (d_bound h x y z u) (d_bound h y x z u)))
      (tω_bound h hs x y z u))) (tω_bound h hs y x z u)).trans_eq ?_
    unfold P
    ring
  have h₂ : |⟪theta p e A,z⟫*⟪p.ω x y,u⟫| ≤ B*P :=
    (tω_bound h hs z x y u).trans_eq (by unfold P; ring)
  have hr' : p.r ≤ 2*Real.sqrt e := by linarith only [hs.r]
  have hc : 2*K+4*B ≤ C B K := by
    unfold C; linarith only [sq_nonneg (B-1/2)]
  rw [g.oneV, mul_assoc p.r ⟪theta p e A,z⟫]
  apply (abs_sub _ _).trans
  rw [abs_mul, abs_mul p.r, abs_of_pos (by positivity : 0 < p.r/2), abs_of_pos hr]
  calc
    _ ≤ Real.sqrt e*((2*K+2*B)*P) + 2*Real.sqrt e*(B*P) := by
      gcongr; exact hs.r
    _ = (2*K+4*B)*Real.sqrt e*P := by ring
    _ ≤ C B K*Real.sqrt e*P := by gcongr

theorem threeV_bound (h : Bounds p B K) (g : Components R p e A)
    (hs : Scale p e A) (hA : 0 < A) (he : 0 < e)
    (x : E) (u v : V) (hu : ⟪u,v⟫ = 0) :
    |R (x,0) (0,u) (0,v) (0,u)| ≤ D A B*e*Real.sqrt e*(‖x‖*‖u‖)*(‖v‖*‖u‖) := by
  have hb := h.B0
  have hr := g.pos
  have ht : ‖theta p e A‖ ≤ e*A := by linarith only [hs.t, mul_pos he hA]
  have hq : |⟪theta p e A,p.adj x v⟫| ≤ e*A*(B*‖x‖*‖v‖) :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul ht (adj_bound h x v) (norm_nonneg _) (by positivity))
  rw [g.threeV,hu,zero_mul,sub_zero,real_inner_self_eq_norm_sq,abs_mul,
    abs_mul (‖u‖^2),abs_of_pos (by positivity : 0 < p.r/2),abs_of_nonneg (sq_nonneg _)]
  calc
    _ ≤ Real.sqrt e*(‖u‖^2*(e*A*(B*‖x‖*‖v‖))) := by gcongr; exact hs.r
    _ = _ := by unfold D; ring

/-- Derive *all ten* bounds in the order and orientation used in SouthPlane.
Only the horizontal and vertical pairs separately have to be orthogonal. -/
theorem entries (h : Bounds p B K) (g : Components R p e A) (sym : Symm R)
    (hA : 0 < A) (he : 0 < e) (he1 : e < 1/4) (heA : e*A < 1/4) :
    SouthPlane.Entries R (C B K) (D A B) (A/4-e*A^2/4) e := by
  have hs := scale h g hA he he1 heA
  have hc : 0 ≤ C B K := by
    unfold C; linarith only [h.B0,h.K0,sq_nonneg B]
  intro x y u v hx hu
  dsimp only
  have hv : ⟪v,u⟫ = 0 := by rw [real_inner_comm,hu]
  refine ⟨horizontal h g hs he x y hx, diagonal h g hs hA he x v, ?_, ?_, ?_, ?_,
    bianchi_bound h g hs x y u v hu, ?_, threeV_bound h g hs hA he x v u hv, ?_⟩
  · rw [sectionQ,swap sym]
    exact (diagonal h g hs hA he y u).trans' (le_of_eq (by ring))
  · rw [g.vert u v hu]
    exact mul_le_mul_of_nonneg_right hs.vert (sq_nonneg _)
  · exact (oneV_bound h g hs x y x v).trans_eq (by ring)
  · rw [swap sym]
    exact (oneV_bound h g hs y x y u).trans_eq (by ring)
  · have hh : |R (x,0) (0,v) (0,u) (y,0)| = |R (x,0) (0,v) (y,0) (0,u)| := by
      rw [swap sym, sym.first (0,v), abs_neg]
    rw [hh]
    apply (mixed_bound h g hs x y v u hv).trans
    calc
      _ ≤ C B K*(‖x‖*‖y‖)*(‖v‖*‖u‖) := by gcongr; linarith only [hc]
      _ = _ := by ring
  · rw [swap sym]
    exact (threeV_bound h g hs hA he y u v hu).trans_eq (by ring)

/-- One amplitude and one scale threshold work simultaneously for all
points and parameters satisfying the same operator norm bounds. -/
theorem uniform (B K : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e ∧ e < 1/4 ∧ e*A < 1/4 ∧
      ∀ {E : Type u} {V : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        [NormedAddCommGroup V] [InnerProductSpace ℝ V],
      ∀ (p : Data E V) (R : Curv (E × V)), Bounds p B K → Components R p e A → Symm R →
      ∀ (x y : E) (u v : V), ‖x‖^2+‖u‖^2 = 1 → ‖y‖^2+‖v‖^2 = 1 →
        ⟪x,y⟫ + ⟪u,v⟫ = 0 → 0 < sectionQ R (x,u) (y,v) := by
  obtain ⟨A,hA,hc⟩ := SouthPlane.choices (C B K)
  refine ⟨A,hA,?_⟩
  filter_upwards [hc (D A B)] with e he'
  obtain ⟨he,he1,heA,_,hc',hd,hL⟩ := he'
  refine ⟨he,he1,heA,?_⟩
  intro E V _ _ _ _ p R h g sym
  exact SouthPlane.all_frames he (by linarith only [he1]) (by rw [mul_comm]; exact hc')
    hd hL R sym (entries h g sym hA he he1 heA)


/-- Fixed identification of the two families of operators in a frame.
There is no bound on either tensor among these hypotheses. -/
structure Compatible (p : Data E V) (ω : E →L[ℝ] E →L[ℝ] V)
    (dω : E →L[ℝ] E →L[ℝ] E →L[ℝ] V) : Prop where
  lo : 1/2 ≤ p.height
  hi : p.height ≤ 1
  grad : ‖p.grad‖ ≤ 1
  alt : ∀ x, p.ω x x = 0
  curv : ∀ x y, p.ω x y = ω x y
  deriv : ∀ x y z, p.dω x y z = dω x y z
  dual : ∀ x y u, ⟪p.adj x u,y⟫ = ⟪p.ω x y,u⟫
  bracket : ∀ u v, ‖p.bracket u v‖ ≤ 2*‖u‖*‖v‖

variable {X : Type*} [TopologicalSpace X] {S : Set X}
  {ω : X → E →L[ℝ] E →L[ℝ] V} {dω : X → E →L[ℝ] E →L[ℝ] E →L[ℝ] V}

/-- The parameter can include the cap point, the connection parameter,
and a choice of orthonormal frame. Compactness is needed only for the
operators before the choices of A and e. -/
theorem compact_bounds (hS : IsCompact S) (hω : ContinuousOn ω S) (hdω : ContinuousOn dω S) :
    ∃ B K : ℝ, 0 ≤ B ∧ 0 ≤ K ∧ ∀ t ∈ S, ∀ p : Data E V,
      Compatible p (ω t) (dω t) → Bounds p B K := by
  letI : SeminormedAddCommGroup (E →L[ℝ] E →L[ℝ] V) := inferInstance
  letI : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] V) := inferInstance
  letI : SeminormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] V) :=
    ContinuousLinearMap.toSeminormedAddCommGroup
  obtain ⟨B,hB⟩ := hS.exists_bound_of_continuousOn (f := ω) hω
  obtain ⟨K,hK⟩ := hS.exists_bound_of_continuousOn (f := dω) hdω
  refine ⟨max B 0,max K 0,le_max_right _ _,le_max_right _ _,?_⟩
  intro t ht p hp
  refine ⟨le_max_right _ _,le_max_right _ _,hp.lo,hp.hi,hp.grad,hp.alt,?_,?_,
    hp.dual,hp.bracket⟩
  · intro x y
    rw [hp.curv]
    exact (ω t).le_of_opNorm₂_le_of_le ((hB t ht).trans (le_max_left _ _)) le_rfl le_rfl
  · intro x y z
    rw [hp.deriv]
    have hh := (dω t).le_of_opNorm₂_le_of_le ((hK t ht).trans (le_max_left _ 0))
      (le_refl ‖x‖) (le_refl ‖y‖)
    exact (dω t x y).le_of_opNorm_le hh z

/-- For a compact continuous family the amplitude and the smallness threshold
are chosen once. The radius and exact curvature formulas can then be supplied
at each point and scale. The quantifiers include the case of zero projections. -/
theorem compact_uniform (hS : IsCompact S) (hω : ContinuousOn ω S) (hdω : ContinuousOn dω S) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e ∧ e < 1/4 ∧ e*A < 1/4 ∧
      ∀ t ∈ S, ∀ (p : Data E V) (R : Curv (E × V)),
        Compatible p (ω t) (dω t) → Components R p e A → Symm R →
        ∀ (x y : E) (u v : V), ‖x‖^2+‖u‖^2 = 1 → ‖y‖^2+‖v‖^2 = 1 →
          ⟪x,y⟫ + ⟪u,v⟫ = 0 → 0 < sectionQ R (x,u) (y,v) := by
  obtain ⟨B,K,_,_,hb⟩ := compact_bounds hS hω hdω
  obtain ⟨A,hA,hc⟩ := uniform B K
  refine ⟨A,hA,?_⟩
  filter_upwards [hc] with e he
  obtain ⟨he0,he1,heA,hs⟩ := he
  refine ⟨he0,he1,heA,?_⟩
  intro t ht p R hp
  exact hs p R (hb t ht p hp)

#print axioms scale
#print axioms entries
#print axioms uniform
#print axioms compact_bounds
#print axioms compact_uniform
end Diameter.EntryBounds
