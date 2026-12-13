import Formal.DirectBand
import Formal.ShapeChain

/-!
# Direct curvature estimate with the actual sine radius and logarithmic parameter
-/
noncomputable section
open Real Filter Topology CapProfile
open scoped RealInnerProductSpace ContDiff
namespace Diameter.Band
open Sine Blend

def motion (k a α t₀ s : ℝ) := clock α t₀ (q k a s)

variable {κ K t₀ α c k a s : ℝ}

theorem motion_smooth (α : ℝ) (ht₀ : 0 < t₀) (ht : 0 < q k a s) :
    ContDiffAt ℝ ∞ (motion k a α t₀) s := by
  have h : ContDiff ℝ ∞ (q k a) := by unfold q; fun_prop
  exact contDiffAt_const.mul ((h.contDiffAt.div_const _).log (div_pos ht ht₀).ne')

theorem motion_deriv (α : ℝ) (ht₀ : 0 < t₀) (hk : 0 < k) (ha : 0 < a)
    (ht : 0 < q k a s) : deriv (motion k a α t₀) s = speed k a s * α := by
  have h := (hasDerivAt_clock α ht₀ ht).comp s (q_deriv hk ha s)
  change deriv (clock α t₀ ∘ q k a) s = _
  rw [h.deriv,speed]
  ring

theorem Settings.window (g : Settings κ K t₀ α c)
    (ht : q k a s ∈ Set.Icc t₀ (finish α t₀)) :
    motion k a α t₀ s ∈ Set.Icc (0 : ℝ) 1 := by
  have h₁ := div_le_div_of_nonneg_right ht.1 g.tpos.le
  have h₂ := div_le_div_of_nonneg_right ht.2 g.tpos.le
  have l := mul_le_mul_of_nonneg_left
    (Real.log_le_log (div_pos g.tpos g.tpos) h₁) g.slow.le
  have u := mul_le_mul_of_nonneg_left
    (Real.log_le_log (div_pos (g.tpos.trans_le ht.1) g.tpos) h₂) g.slow.le
  change clock α t₀ t₀ ≤ clock α t₀ (q k a s) at l
  change clock α t₀ (q k a s) ≤ clock α t₀ (finish α t₀) at u
  exact ⟨(clock_start α g.tpos).symm.trans_le l, u.trans_eq (clock_finish g.slow g.tpos)⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {B : ℝ → E →L[ℝ] E} {D : E →L[ℝ] E}
variable {X Y : E}

/-- In product coordinates this definition computes the shape at a single
angular point. The endomorphism curve B is in one fixed coordinate frame. -/
def shapeAlong (c k a α t₀ : ℝ) (B : ℝ → E →L[ℝ] E) (s : ℝ) :=
  (deriv (w (F c) k a) s / w (F c) k a s) • (1 : E →L[ℝ] E) +
  deriv (motion k a α t₀) s • B (motion k a α t₀ s)

theorem shape_germ (B : ℝ → E →L[ℝ] E) (α : ℝ) (ht₀ : 0 < t₀)
    (hk : 0 < k) (ha : 0 < a) (ht : 0 < q k a s) (c : ℝ) :
    shapeAlong c k a α t₀ B =ᶠ[𝓝 s] ShapeChain.S c k a α t₀ B := by
  have hq := (q_deriv hk ha s).continuousAt
  filter_upwards [hq.eventually (lt_mem_nhds ht)] with x hx
  change 0 < q k a x at hx
  rw [shapeAlong, motion_deriv _ ht₀ hk ha hx, Sine.first (OneProfile.pd c) hk ha,
    ShapeChain.S, ShapeChain.shapeT, smul_add, smul_smul, smul_smul]
  unfold motion speed ShapeChain.speed Sine.w
  congr 2 <;> ring

/-- Input L is the angular covariant derivative of B at the point.
The numerical mixed term uses the normalized h-unit vectors X,Y. -/
theorem Settings.moving [Nontrivial E] (g : Settings κ K t₀ α c)
    (hk : 0 < k) (ha : 0 < a) (hs : k*a*finish α t₀ < 1/8)
    (ht : q k a s ∈ Set.Icc t₀ (finish α t₀))
    (hd : HasDerivAt B D (motion k a α t₀ s))
    (hB : ‖B (motion k a α t₀ s)‖ ≤ K) (hD : ‖D‖ ≤ K)
    {L : E →L[ℝ] E →L[ℝ] E} (hL : ‖L‖ ≤ K)
    (hx : ‖X‖ = 1) (hy : ‖Y‖ = 1) {Q x y : ℝ} (hQ : κ ≤ Q)
    (hxy : x^2+y^2 = 1) :
    let Z := shapeAlong c k a α t₀ B
    let W := w (F c) k a s
    k^2 < x^2*⟪(-deriv Z s - (Z s)^2) X,X⟫ +
      2*x*y*(deriv (motion k a α t₀) s / W * ⟪L X Y - L Y X,X⟫) +
      y^2*Cap.tang Q W (Z s) X Y := by
  have ht' := g.tpos.trans_le ht.1
  have he := shape_germ B α g.tpos hk ha ht' c
  have hz := g.bounds hk ha hs ht
  have hr := ShapeChain.riccati_normalized g.blend.le g.c_lt hk ha g.tpos ht' hd
  dsimp only
  rw [he.deriv_eq,he.self_of_nhds,hr,ShapeChain.S_normalized c α t₀ B ht',
    motion_deriv α g.tpos hk ha ht',inner_sub_left]
  exact g.oblique hz hB hD hL hx hy hQ hxy

#print axioms Settings.moving
end Diameter.Band
