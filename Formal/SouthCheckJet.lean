import Formal.SouthCheckFrame
import Formal.PathEstimates

/-! Explicit structure functions of the connection metric in a moving
orthonormal frame on the round cap. All jets are constructed from the
curvature of the connection and its covariant derivative at the point. -/
open scoped RealInnerProductSpace
noncomputable section
namespace Diameter.SouthCheck
open CapKoszul FourFrame EntryBounds
variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

structure Fields (E V : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] where
  z : ℝ
  grad : E
  ω : E →L[ℝ] E →L[ℝ] V
  D : E →L[ℝ] E →L[ℝ] E →L[ℝ] V
  C : V →L[ℝ] V →L[ℝ] V
  skew : ∀ x y, ω x y = -ω y x
  dskew : ∀ a x y, D a x y = -D a y x
  bianchi : ∀ a x y, D a x y + D x y a + D y a x = 0
  anti : ∀ p q, C p q = -C q p
  cyclic : ∀ p q w, ⟪C p q,w⟫ = ⟪C q w,p⟫
  jac : ∀ p q w, C (C p q) w + C (C q w) p + C (C w p) q = 0
  quat : ∀ p q, ⟪p,q⟫ = 0 → ‖C p q‖^2 = 4*(‖p‖*‖q‖)^2

local notation "T" => E × V
namespace Fields
variable (p : Fields E V) (e A : ℝ)

def r := Real.sqrt e * Real.exp (e*A*p.z/2)
def th : E := (e*A/2) • p.grad
def t (x : T) := ⟪p.th e A,x.1⟫
def dt (x : T) (y : E) := -(e*A/2)*p.z*⟪x.1,y⟫
def dw (x : T) (y z : E) := p.D x.1 y z + (-1/p.r e A) • p.C x.2 (p.ω y z)
def dr (x : T) := p.r e A * p.t e A x

theorem radius_pos (he : 0 < e) : 0 < p.r e A := by unfold r; positivity
theorem radius_sq (he : 0 < e) : (p.r e A)^2 = e*Real.exp (e*A*p.z) := by
  rw [r,mul_pow,Real.sq_sqrt he.le,sq,← Real.exp_add]
  ring_nf

def b (x y : T) : T :=
  (0, (-p.r e A) • p.ω x.1 y.1 - p.t e A x • y.2 + p.t e A y • x.2 +
    (1/p.r e A) • p.C x.2 y.2)

def db (a x y v : T) : ℝ :=
  (⟪a.1,x.1⟫ * ⟪y.1,v.1⟫ - ⟪a.1,y.1⟫ * ⟪x.1,v.1⟫)/2 -
  (p.dr e A a * ⟪p.ω x.1 y.1,v.2⟫ + p.r e A * ⟪p.dw e A a x.1 y.1,v.2⟫) -
  p.dt e A a x.1 * ⟪y.2,v.2⟫ + p.dt e A a y.1 * ⟪x.2,v.2⟫ -
  p.dr e A a / (p.r e A)^2 * ⟪p.C x.2 y.2,v.2⟫

variable [CompleteSpace E] [CompleteSpace V]

def data : Data E V :=
  ⟨p.r e A,p.z,p.grad,(fun x y => p.ω x y), (fun x y z => p.D x y z),
    (fun x u => (p.ω x).adjoint u), (fun u v => p.C u v)⟩

def G (x y : T) : T :=
  ((p.r e A/2) • ((p.ω x.1).adjoint y.2 + (p.ω y.1).adjoint x.2) -
      ⟪x.2,y.2⟫ • p.th e A,
    (-p.r e A/2) • p.ω x.1 y.1 + p.t e A y • x.2 +
      (1/(2*p.r e A)) • p.C x.2 y.2)

def frame : Frame E V :=
  ⟨p.b e A,p.G e A,p.db e A,p.dr e A,p.dt e A,p.dw e A⟩

omit [CompleteSpace E] [CompleteSpace V] in
theorem dw_skew (a : T) (x y : E) : p.dw e A a x y = -p.dw e A a y x := by
  rw [dw,dw,p.dskew _ x y,p.skew x y,map_neg,smul_neg,neg_add]

omit [CompleteSpace E] [CompleteSpace V] in
theorem b_anti (x y : T) : p.b e A x y = -p.b e A y x := by
  apply extp; intro z
  simp only [pair,b,Prod.fst_neg,Prod.snd_neg,inner_zero_left,neg_zero,inner_neg_left,
    inner_add_left,inner_sub_left,real_inner_smul_left,p.skew y.1 x.1,p.anti y.2 x.2]
  ring

omit [CompleteSpace E] [CompleteSpace V] in
theorem db_anti (a x y z : T) : p.db e A a x y z = -p.db e A a y x z := by
  rw [db,db,p.skew x.1 y.1,p.anti x.2 y.2,p.dw_skew e A a x.1 y.1]
  simp only [inner_neg_left]
  ring

theorem koszul (x y z : T) : 2 * pair (p.G e A x y) z =
    pair (p.b e A x y) z - pair (p.b e A y z) x + pair (p.b e A z x) y := by
  simp only [pair,b,G,t,inner_zero_left,inner_add_left,inner_sub_left,real_inner_smul_left,
    ContinuousLinearMap.adjoint_inner_left,real_inner_comm y.2 (p.ω x.1 z.1),
    real_inner_comm x.2 (p.ω y.1 z.1),p.skew z.1 x.1,inner_neg_left,
    p.cyclic z.2 x.2 y.2,p.cyclic x.2 y.2 z.2,real_inner_comm z.2 x.2,
    real_inner_comm z.2 y.2,real_inner_comm y.2 x.2]
  ring

omit [CompleteSpace E] [CompleteSpace V] in
theorem jacobi (he : 0 < e) (x y z w : T) :
    p.db e A x y z w + p.db e A y z x w + p.db e A z x y w =
    pair (p.b e A (p.b e A y z) x) w + pair (p.b e A (p.b e A z x) y) w +
    pair (p.b e A (p.b e A x y) z) w := by
  have hr := p.radius_pos e A he
  have H := congrArg (fun v => ⟪v,w.2⟫) (p.bianchi x.1 y.1 z.1)
  have J := congrArg (fun v => ⟪v,w.2⟫) (p.jac y.2 z.2 x.2)
  simp only [inner_add_left,inner_zero_left] at H J
  simp only [db,dr,dt,dw,t,pair,b,map_zero,ContinuousLinearMap.zero_apply,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
    map_add,map_sub,map_smul,inner_zero_left,inner_zero_right,smul_zero,zero_smul,
    inner_add_left,inner_sub_left,real_inner_smul_left,
    real_inner_comm y.1 x.1,real_inner_comm z.1 y.1,real_inner_comm z.1 x.1,
    p.anti (p.ω y.1 z.1) x.2,p.anti (p.ω z.1 x.1) y.2,p.anti (p.ω x.1 y.1) z.2,
    p.anti y.2 x.2,p.anti z.2 y.2,p.anti x.2 z.2,inner_neg_left]
  rw [show ⟪p.D x.1 y.1 z.1,w.2⟫ = -⟪p.D y.1 z.1 x.1,w.2⟫ - ⟪p.D z.1 x.1 y.1,w.2⟫
    by linarith only [H]]
  rw [show ⟪p.C (p.C y.2 z.2) x.2,w.2⟫ = -⟪p.C (p.C z.2 x.2) y.2,w.2⟫ -
    ⟪p.C (p.C x.2 y.2) z.2,w.2⟫ by linarith only [J]]
  field_simp
  ring

theorem jet (he : 0 < e) : FrameJet (p.frame e A) := by
  refine ⟨p.b_anti e A, p.db_anti e A, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    p.koszul e A, p.jacobi e A he⟩
  · intro x y z
    apply extp
    intro w
    rw [plus]
    simp only [pair,frame,b,t,Prod.fst_add,Prod.snd_add,inner_zero_left,
      map_add,ContinuousLinearMap.add_apply,inner_add_left,inner_add_right,
      inner_sub_left,real_inner_smul_left]
    ring
  · intro s x y
    apply extp
    intro w
    rw [times]
    simp only [pair,frame,b,t,Prod.smul_fst,Prod.smul_snd,inner_zero_left,
      map_smul,ContinuousLinearMap.smul_apply,inner_add_left,real_inner_smul_right,
      inner_sub_left,real_inner_smul_left]
    ring
  · intro a b x y z
    simp only [frame,db,dt,dr,dw,t,Prod.fst_add,Prod.snd_add,map_add,ContinuousLinearMap.add_apply,
      inner_add_left,inner_add_right,real_inner_smul_left]
    ring
  · intro s a x y z
    simp only [frame,db,dt,dr,dw,t,Prod.smul_fst,Prod.smul_snd,map_smul,
      ContinuousLinearMap.smul_apply,inner_add_left,real_inner_smul_left,real_inner_smul_right]
    ring
  · intro a b x y z
    simp only [frame,db,dt,dw,Prod.fst_add,Prod.snd_add,map_add,ContinuousLinearMap.add_apply,
      inner_add_left,inner_add_right,real_inner_smul_left]
    ring
  · intro s a x y z
    simp only [frame,db,dt,dw,Prod.smul_fst,Prod.smul_snd,map_smul,
      ContinuousLinearMap.smul_apply,inner_add_left,real_inner_smul_left,real_inner_smul_right]
    ring
  · intro a b x y z
    simp only [frame,db,Prod.fst_add,Prod.snd_add,inner_add_right]
    ring
  · intro s a x y z
    simp only [frame,db,Prod.smul_fst,Prod.smul_snd,real_inner_smul_right]
    ring

theorem primitives (he : 0 < e) : Primitives (p.data e A) e A (p.frame e A) := by
  refine ⟨p.radius_pos e A he,p.radius_sq e A he,p.skew,p.dw_skew e A,?_,
    p.anti,p.cyclic,p.quat,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro x y u
    simp only [data,ContinuousLinearMap.adjoint_inner_left,real_inner_comm u]
  · intro x y
    simp [frame,b,t,data]
  · intro x u
    simp [frame,b,t,data,theta,th]
  · intro u x
    simp [frame,b,t,data,theta,th]
  · intro u v
    simp [frame,b,t,data]
  · intro x
    rfl
  · intro u
    simp [frame,dr,t]
  · intro x y
    rfl
  · intro x y z
    simp [frame,dw,data]
  · intro u x y
    simp [frame,dw,data]
  · intro a x y u
    simp [frame,db,data]
  · intro a x u y
    simp [frame,db]
  · intro a x u v
    simp [frame,db,dw]
  · intro a u x z
    exact p.db_anti e A a (W u) (H x) z
  · intro a u v x
    simp [frame,db]
  · intro a u v w
    simp [frame,db,dw,dt,data]
    ring
  · intro x y ho
    have hy : ⟪y,x⟫ = 0 := (real_inner_comm x y).trans ho
    simp [dG,frame,db,ho,hy,real_inner_self_eq_norm_sq]
    ring

def tensor (he : 0 < e) : Curv (E × V) := (p.jet e A he).alg.tensor

theorem apply_tensor (he : 0 < e) (a b c d : T) :
    p.tensor e A he a b c d = curv (p.frame e A) a b c d :=
  (p.jet e A he).alg.eval a b c d

theorem rules (he : 0 < e) : Rules (p.tensor e A he) (p.data e A) e A (p.frame e A) :=
  ⟨p.primitives e A he,p.koszul e A,p.apply_tensor e A he⟩

theorem symmetric (he : 0 < e) : Symm (p.tensor e A he) := (p.jet e A he).alg.sym

end Fields

open Filter Topology
variable [CompleteSpace E] [CompleteSpace V]

/-- The frame terms, sectional form, symmetries, compact cap estimate
and the two common profile functions now start with only the connection
curvature and its skew covariant derivative, subject to Bianchi. -/
theorem fixed_cap {X : Type*} [TopologicalSpace X] {S : Set X}
    (p : X → Fields E V)
    (hS : IsCompact S) (hω : ContinuousOn (fun s => (p s).ω) S)
    (hdω : ContinuousOn (fun s => (p s).D) S)
    (hz : ∀ s ∈ S, 1/2 ≤ (p s).z ∧ (p s).z ≤ 1 ∧ ‖(p s).grad‖ ≤ 1) :
    ∃ A e L : ℝ, ∃ F w : ℝ → ℝ, 0 < A ∧ 0 < e ∧ e < 1/4 ∧ e*A < 1/4 ∧
      Splice.Good L e A F w ∧ PathEstimates.Cover L e A F w ∧ DoubleWarp.ProductStages L F w ∧
      ∀ t ∈ S, ∀ (x y : E) (u v : V), ‖x‖^2+‖u‖^2 = 1 → ‖y‖^2+‖v‖^2 = 1 →
          ⟪x,y⟫ + ⟪u,v⟫ = 0 → 0 < curv ((p t).frame e A) (x,u) (y,v) (x,u) (y,v) := by
  obtain ⟨A, hA, ha⟩ := EntryBounds.compact_uniform hS hω hdω
  obtain ⟨c, hc, h⟩ := (nhdsGT_basis (0:ℝ)).eventually_iff.mp ha
  obtain ⟨e, L, F, w, he, hec, he1, heA, g, hp⟩ := DoubleWarp.choose_global hA hc
  refine ⟨A,e,L,F,w,hA,he,he1,heA,g,PathEstimates.cover g,hp,?_⟩
  intro t ht x y u v h1 h2 hxy
  have hP := (p t).primitives e A he
  have hT := hz t ht
  have hC : Compatible ((p t).data e A) (p t).ω (p t).D := by
    refine ⟨hT.1,hT.2.1,hT.2.2,?_,fun _ _ => rfl,fun _ _ _ => rfl,hP.dual,bracket_bound hP⟩
    intro z
    apply ext_inner_right ℝ
    intro w
    have hn := congrArg (fun v => ⟪v,w⟫) (hP.skew z z)
    simp only [inner_neg_left] at hn
    rw [inner_zero_left]
    linarith only [hn]
  have hq := (h ⟨he,hec⟩).2.2.2 t ht _ _ hC (components ((p t).rules e A he))
    ((p t).symmetric e A he) x y u v h1 h2 hxy
  exact hq

#print axioms fixed_cap
#print axioms Fields.primitives
#print axioms Fields.symmetric
end Diameter.SouthCheck
