import Formal.FourFrame
import Formal.Southern

/-!
# A second southern positivity proof using only two projected directions

No Plücker coordinates and no signed trace estimate are used in this argument.
Each of the ten independent entries tested in an adapted frame is specified
in 'Entries'. Bounds are homogeneous and allow any vanishing projection.
The geometric work left as input is to identify the Riemann tensor and
verify those ten entries from the connection formulas at each point.
-/
open scoped RealInnerProductSpace
open Diameter.FourFrame Filter Topology
noncomputable section
namespace Diameter.SouthPlane

def margin (e H m n W : ℝ) : ℝ := H^2/4 + e*(m^2+n^2) + W^2/(4*e)

def model (C D L e H m n W : ℝ) : ℝ :=
    (1-C*e)*H^2 + e*L*(m^2+n^2) + 1/(2*e)*W^2 -
    2*(C*Real.sqrt e*H*m + C*Real.sqrt e*H*n + C*H*W + C*m*n +
       D*e*Real.sqrt e*m*W + D*e*Real.sqrt e*n*W)

theorem absorb {C D L e H m n W : ℝ} (hmn : m*n = H*W)
    (he : 0 < e) (he1 : e ≤ 1) (hc : C*e ≤ 1/4)
    (hd : 4*e*(16*C^2+2*D^2) ≤ 1) (hL : 8*C^2+2 ≤ L) :
    margin e H m n W ≤ model C D L e H m n W := by
  have hh (j : ℝ) : 2*(C*Real.sqrt e*H*j) ≤ H^2/8+8*C^2*e*j^2 := by
    nlinarith only [sq_nonneg (H-8*C*Real.sqrt e*j),
      congrArg (fun t => C^2*t*j^2) (Real.sq_sqrt he.le)]
  have hv (j : ℝ) : 2*(D*e*Real.sqrt e*j*W) ≤ e*j^2+D^2*e^2*W^2 := by
    nlinarith only [sq_nonneg (Real.sqrt e*j-D*e*W),
      congrArg (fun t => t*j^2) (Real.sq_sqrt he.le)]
  have hhw : 4*C*H*W ≤ H^2/4+16*C^2*W^2 := by
    nlinarith only [sq_nonneg (H-8*C*W)]
  have hw : 16*C^2 + 2*D^2*e^2 ≤ 1/(4*e) := by
    apply (le_div_iff₀ (show (0:ℝ)<4*e by positivity)).mpr
    rw [mul_comm]
    apply le_trans _ hd
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact add_le_add le_rfl (mul_le_of_le_one_right (by positivity) (by nlinarith))
  have h1 := mul_le_mul_of_nonneg_right hc (sq_nonneg H)
  have h2 := mul_le_mul_of_nonneg_right hw (sq_nonneg W)
  have h3 := mul_le_mul_of_nonneg_right hL (show 0 ≤ e*(m^2+n^2) by positivity)
  have hsplit : 1/(2*e)*W^2 = W^2/(4*e)+1/(4*e)*W^2 := by field_simp; ring
  unfold margin model
  rw [hsplit, mul_assoc C m n, hmn]
  linarith only [h1,h2,h3,hh m,hh n,hv m,hv n,hhw]

theorem margin_pos {e a b c d : ℝ} (he : 0 < e)
    (h₁ : 0 < a^2+c^2) (h₂ : 0 < b^2+d^2) :
    0 < margin e (a*b) (a*d) (c*b) (c*d) := by
  have ht : 0 < (a*b)^2+(a*d)^2+(c*b)^2+(c*d)^2 := by
    nlinarith only [mul_pos h₁ h₂]
  unfold margin
  by_cases hh : a*b = 0
  · by_cases hw : c*d = 0
    · have hm : 0 < (a*d)^2+(c*b)^2 := by rw [hh,hw] at ht; linarith
      positivity
    · positivity
  · positivity

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The four diagonal and six off-diagonal bounds. Inputs A,B,C',D'
are respectively horizontal, vertical, horizontal, vertical. The vertical
orientations are not reversed, and we use absolute values on the cross terms. -/
def Entries (R : Curv (E × V)) (C D L e : ℝ) : Prop :=
  ∀ (x y : E) (u v : V), ⟪x,y⟫ = 0 → ⟪u,v⟫ = 0 →
  let A : E × V := (x,0)
  let B : E × V := (0,u)
  let F : E × V := (y,0)
  let G : E × V := (0,v)
  let H := ‖x‖*‖y‖
  let m := ‖x‖*‖v‖
  let n := ‖u‖*‖y‖
  let W := ‖u‖*‖v‖
  (1-C*e)*H^2 ≤ sectionQ R A F ∧
  e*L*m^2 ≤ sectionQ R A G ∧
  e*L*n^2 ≤ sectionQ R B F ∧
  1/(2*e)*W^2 ≤ sectionQ R B G ∧
  |R A F A G| ≤ C*Real.sqrt e*H*m ∧
  |R A F B F| ≤ C*Real.sqrt e*H*n ∧
  |R A F B G| ≤ C*H*W ∧
  |R A G B F| ≤ C*m*n ∧
  |R A G B G| ≤ D*e*Real.sqrt e*m*W ∧
  |R B F B G| ≤ D*e*Real.sqrt e*n*W

theorem all_frames {C D L e : ℝ} (he : 0 < e) (he1 : e ≤ 1) (hc : C*e ≤ 1/4)
    (hd : 4*e*(16*C^2+2*D^2) ≤ 1) (hL : 8*C^2+2 ≤ L)
    (R : Curv (E × V)) (sym : Symm R) (h : Entries R C D L e)
    (x y : E) (u v : V) (h₁ : ‖x‖^2+‖u‖^2 = 1)
    (h₂ : ‖y‖^2+‖v‖^2 = 1) (ho : ⟪x,y⟫ + ⟪u,v⟫ = 0) :
    0 < sectionQ R (x,u) (y,v) := by
  refine reduction R sym ?_ x y u v h₁ h₂ ho
  intro X Y U V' hx hu h1 h2
  have ha := absorb (show (‖X‖*‖V'‖)*(‖U‖*‖Y‖) = (‖X‖*‖Y‖)*(‖U‖*‖V'‖) by ring)
    he he1 hc hd hL
  refine lt_of_lt_of_le (margin_pos he h1 h2) (ha.trans ?_)
  obtain ⟨a,b,c,d,i,j,k,l,p,q⟩ := h X Y U V' hx hu
  have exp := expand R sym (X,0) (0,U) (Y,0) (0,V')
  simp only [Prod.mk_add_mk, add_zero,zero_add] at exp
  rw [exp]
  unfold model
  linarith only [a,b,c,d,(abs_le.mp i).1,(abs_le.mp j).1,(abs_le.mp k).1,
    (abs_le.mp l).1,(abs_le.mp p).1,(abs_le.mp q).1]

/-- The amplitude is fixed before D, which may depend on it. At R=π/3
the Hessian contribution is at least e*(A/4-e*A²/4).
The final e can be made smaller than any additional positive cutoff. -/
theorem choices (C : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ D : ℝ, ∀ᶠ e : ℝ in 𝓝[>] 0,
      0 < e ∧ e < 1/4 ∧ e*A < 1/4 ∧ 0 < A/4 - e*A^2/4 ∧
      e*C ≤ 1/4 ∧ 4*e*(16*C^2+2*D^2) ≤ 1 ∧ 8*C^2+2 ≤ A/4 - e*A^2/4 := by
  let A := 4*(8*C^2+3)
  have hA : 0 < A := by unfold A; positivity
  refine ⟨A,hA,?_⟩
  intro D
  have ht : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have up (z b : ℝ) (hb : 0 < b) : ∀ᶠ e : ℝ in 𝓝[>] 0, e*z < b :=
    (ht.mul_const z).eventually_lt_const (by simpa)
  filter_upwards [self_mem_nhdsWithin,ht.eventually_lt_const (by norm_num : (0:ℝ)<1/4),
    up A (1/4) (by norm_num),up C (1/4) (by norm_num),up (4*(16*C^2+2*D^2)) 1 zero_lt_one,
    up (A^2) 4 (by norm_num)] with e he he1 he2 he3 he4 he5
  have hx : 8*C^2+2 ≤ A/4 - e*A^2/4 := by
    have hy : A = 4*(8*C^2+3) := rfl
    linarith only [he5,hy]
  exact ⟨he,he1,he2,by linarith [sq_nonneg C],he3.le,by linarith only [he4],hx⟩

#print axioms absorb
#print axioms all_frames
#print axioms choices
end Diameter.SouthPlane
