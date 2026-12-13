import Formal.Cap
import Formal.Middle
import Mathlib.Topology.MetricSpace.Bounded

/-!
Combining actual quantities in §§4–5. This file does not define a smooth
homotopy sphere or assign a Riemannian metric to one. In the last theorem
the metric-space hypotheses describe precisely the two meridian bounds
and the lower bound from the radial coordinate. They are separate from
the real analytic parameter choice.
-/
noncomputable section
open Real CapProfile
namespace Diameter.Assembly

/-- The routes through the two poles give a global bound, without a
compactness hypothesis or an assumption that all pairs admit minimizers. -/
theorem diameter_from_poles {X : Type*} [PseudoMetricSpace X]
    (N S : X) (ρ : X → ℝ) (L : ℝ)
    (hn : ρ N = 0) (hs : ρ S = L)
    (lip : ∀ x y, ρ x - ρ y ≤ dist x y)
    (north : ∀ x, dist x N ≤ ρ x)
    (south : ∀ x, dist x S ≤ L - ρ x) :
    Metric.diam (Set.univ : Set X) = L := by
  have he : L ≤ dist S N := by simpa [hs,hn] using lip S N
  have hL : 0 ≤ L := by linarith [north S, dist_nonneg (x:=S) (y:=N)]
  have hb (x y : X) : dist x y ≤ L := by
    have h₁ := dist_triangle_right x y N
    have h₂ := dist_triangle_right x y S
    linarith [north x,north y,south x,south y]
  have bdd : Bornology.IsBounded (Set.univ : Set X) :=
    Metric.isBounded_iff.mpr ⟨L, fun x _ y _ => hb x y⟩
  exact le_antisymm (Metric.diam_le_of_forall_dist_le hL (fun x _ y _ => hb x y))
    (he.trans (Metric.dist_le_diam_of_mem bdd (Set.mem_univ _) (Set.mem_univ _)))

def length (T k s : ℝ) := Middle.poleDistance T (f T) (slope T) k s
def band (T k s : ℝ) := Middle.span k (s * f T) (slope T)
def w (T k s : ℝ) := Middle.warp k (s * f T) (slope T)

/-- Two true first derivatives at the joins with the profile used in the draft. -/
theorem joins {T k s : ℝ} (hT : 0 < T) (hk : 1 < k) (hs : 0 < s) :
    HasDerivAt (fun z => if z ≤ 0 then s*f (T+z/s) else w T k s z) (slope T) 0 ∧
    HasDerivAt (fun z => if z ≤ band T k s then w T k s z
      else s*f (T+(band T k s-z)/s)) (-slope T) (band T k s) :=
  Middle.scaled_joins (hasDerivAt_f T) (f_pos hT) (by linarith) hs

/-- Order of choices. The fixed-cap lower bound μ may be arbitrarily small
and may depend on t₀ and α. The scalar conditions on the middle are verified
throughout its closed interval. -/
theorem analytic_parameters {κ : ℝ} (hkappa : 0 < κ) (K : ℝ) :
    ∃ t₀ α : ℝ, 1 ≤ t₀ ∧ 8/κ ≤ t₀ ∧ 0 < α ∧ small α K ∧
      (2*K*α)^2 < κ/16 ∧
    let T := finish α t₀
    0 < T ∧ clock α t₀ T = 1 ∧
    ∀ μ η b : ℝ, 0 < μ → 0 < η → 0 < b →
    ∃ k s : ℝ, 1 < k ∧ k < 2 ∧ 0 < s ∧ s < b ∧
      1 < μ/s^2 ∧ π-η < band T k s ∧ π-η < length T k s ∧ length T k s < π ∧
      ∀ z : ℝ, 0 ≤ z → z ≤ band T k s →
        0 < w T k s z ∧
        1 < -deriv (deriv (w T k s)) z / w T k s z ∧
        1 < (1-(deriv (w T k s) z)^2)/(w T k s z)^2 := by
  obtain ⟨t₀,α,ht,ht',ha,hsmall,hcross⟩ := Cap.choices K hkappa
  have ht₀ : 0 < t₀ := by linarith
  let T := finish α t₀
  have hT : 0 < T := ht₀.trans (finish_gt_start ha ht₀)
  refine ⟨t₀,α,ht,ht',ha,hsmall,hcross,hT, clock_finish ha ht₀, ?_⟩
  intro μ η b hμ hη hb
  obtain ⟨k,s,hk,hk',hs,hs',hscale,hE,hband,hl,hu⟩ :=
    Middle.exists_from_below hμ hT (f_pos hT) (slope_pos _) (slope_lt_one hT) hη hb
  refine ⟨k,s,hk,hk',hs,hs',hscale,hband,hl,hu,?_⟩
  intro z hz hz'
  have hp := mul_pos hs (f_pos hT)
  obtain ⟨hr,hm⟩ := Middle.middle_curvature hk hp hE hz hz'
  exact ⟨Middle.warp_pos (by linarith) hp (slope T) hz hz',hr,
    lt_trans (by nlinarith : 1 < k^2) hm⟩

/-- Conditional identification of the analytic length with the diameter.
X, dist, N, S and the radial estimates must be supplied for each k,s.
The geometric realization and its smooth type are separate problems. -/
theorem near_pi {T μ η : ℝ} (hT : 0 < T) (hμ : 0 < μ) (hη : 0 < η) :
    ∃ k s : ℝ, 1 < k ∧ k < 2 ∧ 0 < s ∧ 1 < μ/s^2 ∧
      (slope T)^2 + k^2 * (s*f T)^2 < 1 ∧ π - η < length T k s ∧
      length T k s < π ∧
      ∀ (X : Type) [PseudoMetricSpace X] (N S : X) (ρ : X → ℝ),
        ρ N = 0 → ρ S = length T k s → (∀ x y, ρ x - ρ y ≤ dist x y) →
        (∀ x, dist x N ≤ ρ x) → (∀ x, dist x S ≤ length T k s - ρ x) →
        π-η < Metric.diam (Set.univ : Set X) ∧ Metric.diam (Set.univ : Set X) < π := by
  obtain ⟨k,s,hk,hk',hs,_,hscale,hE,_,hl,hu⟩ :=
    Middle.exists_from_below hμ hT (f_pos hT) (slope_pos _) (slope_lt_one hT) hη zero_lt_one
  refine ⟨k,s,hk,hk',hs,hscale,hE,hl,hu,?_⟩
  intro X _ N S ρ hn hsouth hlip h₁ h₂
  rw [diameter_from_poles N S ρ _ hn hsouth hlip h₁ h₂]
  exact ⟨hl,hu⟩

#print axioms diameter_from_poles
#print axioms joins
#print axioms analytic_parameters
#print axioms near_pi
end Diameter.Assembly
