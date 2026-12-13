import Formal.FullPrescription
import RefereeBand

/-!
# Independent assembly of the two propositions for all prescribed sequences

The only geometry inputs here are the statements from the archived project.
Every power starts from the original quaternionic marking. The bound in
Hausdorff measure holds for every index, even in nonmonotone sequences.
No assertion about the mapping class of the attaching diffeomorphism enters.
-/
noncomputable section
open Real Filter Topology Set GromovHausdorff MeasureTheory Module
open scoped RealInnerProductSpace ContDiff ENNReal
namespace Diameter.Paper
open MarkedDouble AngularProof MetricPath TwistMark BandLimit
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 450000
set_option synthInstance.maxSize 5000
set_option maxRecDepth 7000

private theorem ratio_one {d : ℝ} (hd : 0 < d) (hle : d < π) : 1 < π/d :=
  (one_lt_div hd).mpr hle

private theorem unscale (d : ℝ) : π / (π / d) = d := by
  rw [div_div_eq_mul_div, mul_comm, mul_div_cancel_right₀ _ pi_pos.ne']

/-- Feed the actual witness of Proposition 1 to Proposition 2 directly,
    even for diameters no greater than π/2. -/
theorem refereed_generator :
    ∃ g : Angular dpr, Positive g Six ∧
      ∀ d : ℝ, 0 < d → d < π → ∃ b : Schedule,
        b.L = d ∧ Intrinsic g b d ∧
          (letI := charts b.length_pos dpr
           letI := manifold b.length_pos dpr
           AllIndependent (ExplicitDisk.metric g b)) := by
  obtain ⟨g,hg,_,_⟩ := original_path
  obtain ⟨_,_,_,_,_,_,_,make⟩ := proposition_two g dim7 dim2 hg
  refine ⟨g,hg,?_⟩
  intro d hd hle
  obtain ⟨b,_,_,_,hk,_,hi,hs⟩ := make (π/d) (ratio_one hd hle) 1 one_pos
  rw [unscale] at hi
  exact ⟨b,by rw [Schedule.L,hk,unscale],hi,hs⟩

abbrev RefPaths := ∀ i : Fin 28, Angular (power dpr i.val)

def RefCommon (p : RefPaths) (b : ℕ → Schedule) (c T : ℝ) :=
  Common (marks := fun i : Fin 28 => power dpr i.val) p Six b c T

/-- The choice of diameter sequence cannot change the limiting metric space
    when the constant c is fixed, even across different angular families. -/
theorem referee_same_limit {p q : RefPaths} {b d : ℕ → Schedule} {c T U : ℝ}
    (h : Common (marks := fun i : Fin 28 => power dpr i.val) p Six b c T)
    (j : Common (marks := fun i : Fin 28 => power dpr i.val) q Six d c U) :
    toGHSpace h.Limit = toGHSpace j.Limit := by
  apply toGHSpace_eq_toGHSpace_iff_isometryEquiv.mpr
  let e : h.Limit ≃ j.Limit := Equiv.refl _
  exact ⟨⟨e,Isometry.of_dist_eq (fun _ _ => rfl)⟩⟩

/-- The common family is chosen before any sequence of diameters. The
    lower bound v is independent of the sequence, the index and the marking. -/
theorem refereed_prescription :
    ∃ (p : RefPaths) (c T v : ℝ), 0 < c ∧ c < 1/2 ∧ 0 < v ∧
      (∀ i, Positive (p i) Six) ∧
      ∀ D : ℕ → ℝ, (∀ n, π/2 < D n ∧ D n < π) →
        Tendsto D atTop (𝓝 π) →
        ∃ (b : ℕ → Schedule)
          (h : Common (marks := fun i : Fin 28 => power dpr i.val) p Six b c T),
          (∀ n, (b n).L = D n) ∧
          (∀ n i, Certified (p i) Six (b n) ∧ Intrinsic (p i) (b n) (D n) ∧
            ENNReal.ofReal v ≤ intrinsicMeasure 7 (Actual (p i) (b n)) ∧
            intrinsicMeasure 7 (Actual (p i) (b n)) < ⊤) ∧
          Metric.diam (univ : Set h.Limit) = π ∧
          dimH (univ : Set h.Limit) = 7 ∧
          0 < intrinsicMeasure 7 h.Limit ∧ intrinsicMeasure 7 h.Limit < ⊤ ∧
          (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ i, ghDist (Actual (p i) (b n)) h.Limit < ε) ∧
          (∀ σ : ℕ → Fin 28, Tendsto (fun n => toGHSpace (Actual (p (σ n)) (b n)))
             atTop (𝓝 (toGHSpace h.Limit))) := by
  obtain ⟨p,hp,_⟩ := original_family
  obtain ⟨t,α,c,ht,ha,hc,hc',make⟩ :=
    simultaneous (marks := fun i : Fin 28 => power dpr i.val) (paths := p) dim7 dim2 hp
  let T := CapProfile.finish α t
  have ht' : 0 < T := ht.trans (CapProfile.finish_gt_start ha ht)
  obtain ⟨d,hd,bandok⟩ := referee_band hc (by linarith) ht'
  have hg : 0 < π/4 := by positivity
  have hs : π/4 < π/2 := by linarith [pi_pos]
  obtain ⟨v,hv,vol⟩ := uniform_image_floor (annulus_nonempty (E := Space) hg hs)
    (annulusLip_pos hc)
  refine ⟨p,c,T,v,hc,hc',hv,hp,?_⟩
  intro D rangeD convD
  let k : ℕ → ℝ := fun n => π / D n
  have hD (n : ℕ) : 0 < D n := (by positivity : 0 < π/2).trans (rangeD n).1
  have hk (n : ℕ) : 1 < k n := ratio_one (hD n) (rangeD n).2
  have hl (n : ℕ) : k n < 2 := (div_lt_iff₀ (hD n)).mpr (by linarith [(rangeD n).1])
  have limk : Tendsto k atTop (𝓝 1) := by
    simpa [k,pi_pos.ne'] using (tendsto_const_nhds (x := π)).div convD pi_pos.ne'
  choose b h₁ h₂ h₃ h₄ h₅ cert using fun n =>
    make (k n) (hk n) (min (k n-1) d) (lt_min (sub_pos.mpr (hk n)) hd)
  have len (n : ℕ) : (b n).L = D n := by rw [Schedule.L,h₄]; exact unscale _
  have tm (n : ℕ) : (b n).T = T := by rw [Schedule.T,h₁,h₂]
  have gl (n : ℕ) : 1 < (b n).k := (hk n).trans_eq (h₄ n).symm
  have h : Common (marks := fun i : Fin 28 => power dpr i.val) p Six b c T := by
    refine ⟨hc,hc',ht',h₃,tm,gl,fun n => (h₄ n).trans_lt (hl n),?_,?_,cert⟩
    · simpa only [h₄] using limk
    · have l0 : Tendsto (fun n => k n - 1) atTop (𝓝 0) := by
        simpa using limk.sub_const 1
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds l0
        (fun n => (b n).ha.le) (fun n => (lt_min_iff.mp (h₅ n)).1.le)
  refine ⟨b,h,len,?_,h.diam,?_,?_,?_,fun _ he => h.uniform_limit he,h.limit_for_any_order⟩
  · intro n i
    have fit : Fits (b n).c (b n).k (b n).scale (b n).T (π/16) 1 := by
      rw [h₃,h₄,tm]
      exact bandok _ _ (hk n) (hl n) (b n).ha (lt_min_iff.mp (h₅ n)).2
    have lo := vol _ _ _ (actual_lip (p i) (b n) hc (h₃ n) (gl n) fit)
      (reads _ hg hs)
    have hi := actual_finite (p i) (b n)
    rw [TwistMark.real_dimension] at lo hi
    refine ⟨cert n i,?_,lo,hi⟩
    rw [← len n]
    exact (cert n i).1.distance
  · have hd' := Suspension.dim_eq (h.modelHomeo (Suspension.D c) h.uniform h.distinct).toEquiv
      (h.distance_at (Suspension.D c) h.uniform h.distinct) h.positive
    simpa only [TwistMark.real_dimension, Nat.cast_ofNat] using hd'
  · simpa only [TwistMark.real_dimension] using h.limit_noncollapse
  · simpa only [TwistMark.real_dimension] using h.limit_finite

#print axioms refereed_generator
#print axioms referee_same_limit
#print axioms refereed_prescription
end Diameter.Paper
