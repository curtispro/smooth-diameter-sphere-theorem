import Formal.TwistBase
import Formal.TwistRemoval
import Formal.InverseProfile

/-!
# Removing the product quotient in one step

For 0 ≤ t < 1 replace r by r + t / (1 - t). Its spatial derivatives
are unchanged, and the relevant denominators increase. The inverse
squared radius extends smoothly to zero at t = 1. The quotient has
a smooth limit there even though the radii tend to infinity.
-/
open scoped Quaternion ContDiff Topology RealInnerProductSpace InnerProduct
open Diameter.Compression Diameter.TwistMark
noncomputable section
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 3000000
namespace Diameter.TwistMetric

namespace Base
variable (b : Base)

def data : Family.Data Space Lie where
  W := b.W
  K := infinitesimal
  r := b.r
  smoothW := b.smoothW
  smoothK := inf_smooth
  smoothR := b.smoothR
  radius := b.radius

def underlying := b.data.underlying

theorem underlying_apply (x X Y : Space) :
    b.underlying x X Y = ⟪b.W x X,b.W x Y⟫ := rfl

def raiseRadius (s : ℝ) (hs : 0 ≤ s) : Base where
  W := b.W
  r := fun x => b.r x + s
  frame := b.frame
  smoothW := b.smoothW
  cap := b.cap
  smoothR x hx := (b.smoothR x hx).add contDiffAt_const
  radius x hx := add_pos_of_pos_of_nonneg (b.radius x hx) hs
  same x hx := congrArg (· + s) (b.same x hx)

def removal := b.data.removal

theorem removal_end : b.removal 1 = b.underlying := b.data.removal_end

theorem removal_start : b.removal 0 = b.tensor 0 := by
  funext x
  ext X Y
  rw [removal,Family.Data.removal_apply,Family.Data.dual_before _ zero_lt_one, tensor_apply,m, zero_smul ℝ (b.c x)]
  simp only [zero_div, add_zero]
  rfl

theorem removal_before {t : ℝ} (ht : t ∈ Set.Ico (0:ℝ) 1) :
    b.removal t = (b.raiseRadius (t/(1-t)) (div_nonneg ht.1 (sub_pos.mpr ht.2).le)).tensor 0 := by
  funext x
  ext X Y
  rw [removal,Family.Data.removal_apply,Family.Data.dual_before _ ht.2,tensor_apply,m,zero_smul ℝ ((b.raiseRadius (t/(1-t)) (div_nonneg ht.1 (sub_pos.mpr ht.2).le)).c x)]
  rfl

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
open MetricPath

theorem underlying_admissible (hb : Curved V b.underlying) :
    Admissible V b.underlying := by
  refine ⟨?_,?_,hb⟩
  · intro x X hx _ hX
    rw [underlying_apply,real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr ((map_ne_zero_iff _ (b.injective x hx)).mpr hX))
  · intro x X Y _ _ _
    rw [underlying_apply,underlying_apply,real_inner_comm]

theorem tensor_admissible (t : ℝ) (hc : Curved V (b.tensor t)) :
    Admissible V (b.tensor t) :=
  ⟨fun x X hx _ hX => b.positive t x X hx hX,
    fun x X Y hx _ _ => b.symmetric t x X Y hx,hc⟩

theorem removal_route (hr : ∀ s : ℝ, ∀ hs : 0 ≤ s, Curved V ((b.raiseRadius s hs).tensor 0))
    (hb : Curved V b.underlying) : Route V (b.tensor 0) b.underlying := by
  refine ⟨b.removal,by rw [removal_start];exact Same.refl _, by rw [removal_end];exact Same.refl _,?_⟩
  intro t ht
  refine ⟨?_,b.data.smooth_removal t ht⟩
  rcases ht.2.eq_or_lt with he|he
  · rw [he,removal_end]
    exact b.underlying_admissible hb
  · rw [b.removal_before (t := t) ⟨ht.1,he⟩]
    exact tensor_admissible _ _ (hr _ _)

theorem connection_route (hc : ∀ t ∈ Set.Icc (0:ℝ) 1, Curved V (b.tensor t)) :
    Route V (b.tensor 0) (pullback generator (b.tensor 0)) :=
  ⟨b.tensor,Same.refl _,fun x X Y hx _ _ => b.endpoint x hx X Y,
    fun t ht => ⟨b.tensor_admissible t (hc t ht),b.smooth t⟩⟩

#print axioms raise_losses
#print axioms removal_route
#print axioms connection_route
end Base
end Diameter.TwistMetric
