import Formal.AngularCorrespondence
import Formal.AngularSequence

/-!
# Reduction of common GH convergence to the two curve-transfer properties

The angle-preserving bijection on all points and the polar distance
identities are constructed, not assumptions. The hypotheses left here
are the curve transfer statements in the regular region for a specified
target polar metric. In particular, none of the hypotheses postulates
any metric distortion bound or convergence.
-/
noncomputable section
open Real Filter Topology Set Module GromovHausdorff
open scoped RealInnerProductSpace ContDiff
namespace Diameter.AngularProof
open MarkedDouble BandLimit
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ E] [Nontrivial E]
  {I : Type*} {marks : I → Mark E} {paths : ∀ i, Angular (marks i)}
  {b : ℕ → Schedule} {c T : ℝ} (h : Common paths V b c T)
  {Y : Type} [MetricSpace Y] (Q : Polar Y) (j : Double E π ≃ Y)
  (hj : ∀ x, Q.angle (j x) = level x) (hs : Q.scale = 1)

/-- These are precisely the two geodesic tracing hypotheses. -/
def Traces (n : ℕ) (i : I) : Prop :=
  let P := actualPolar (paths i) (b n) (h.k_gt n)
  let f := (correspondence (paths i) (b n)).trans j
  let U := roundRegion (b n).k (b n).scale T
  let w := radius c (b n).k (b n).scale
  Transfer P Q f U w (link c) ∧ Transfer Q P f.symm U (link c) w

def Common.pairing (hj : ∀ x, Q.angle (j x) = level x) (hs : Q.scale = 1) (n : ℕ) (i : I) (ht : Traces h Q j n i) :
    Pairing (Actual (paths i) (b n)) Y c (b n).k (b n).scale T where
  P := actualPolar (paths i) (b n) (h.k_gt n)
  Q := Q
  f := (correspondence (paths i) (b n)).trans j
  angle_eq x := (hj _).trans (angle_match _ _ (h.k_gt n) x)
  approx_scale := rfl
  limit_scale := hs
  forward := ht.1
  reverse := ht.2

variable [Nonempty Y] [CompactSpace Y]
include h hj hs

theorem Common.gh_of_traces (ht : ∀ n i, Traces h Q j n i) (σ : ℕ → I) :
    Tendsto (fun n => ghDist (Actual (paths (σ n)) (b n)) Y) atTop (𝓝 0) :=
  gh_tendsto h.positive (by linarith [h.small]) h.k_limit h.scale_limit
    (fun n => (h.k_gt n).le) (fun n => (b n).ha)
    (fun n => h.pairing Q j hj hs n (σ n) (ht n _))

theorem Common.uniform_gh_of_traces (ht : ∀ n i, Traces h Q j n i)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ i, ghDist (Actual (paths i) (b n)) Y < δ := by
  let ε := δ / π
  have he : 0 < ε := div_pos hδ pi_pos
  obtain ⟨γ, hγ, hγ'⟩ := exists_between
    (lt_min (show 0 < π / 2 by positivity) (show 0 < δ / 2 / (1 + ε) by positivity))
  obtain ⟨hγ₁, hγ₂⟩ := lt_min_iff.mp hγ'
  have he' : ε * π = δ := div_mul_cancel₀ _ pi_pos.ne'
  have hsmall := (lt_div_iff₀ (by positivity : 0 < 1 + ε)).mp hγ₂
  filter_upwards [h.fits hγ hγ₁ he] with n hn i
  exact (gh_of_fits (h.pairing Q j hj hs n i (ht n i)) (h.k_gt n).le hγ he hn).trans_lt
    (by linarith)

#print axioms Common.gh_of_traces
#print axioms Common.uniform_gh_of_traces
end Diameter.AngularProof
