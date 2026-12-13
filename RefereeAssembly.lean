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

section Radius
open CapProfile

/-- The paper's sufficient upper endpoint. It is independent of the target diameter. -/
def linkBound (t α : ℝ) : ℝ := f t / (4 * finish α t)

theorem linkBound_range {t α : ℝ} (ht : 0 < t) (ha : 0 < α) :
    0 < linkBound t α ∧ linkBound t α < 1/4 := by
  have htT := finish_gt_start ha ht
  have hT := ht.trans htT
  have hf : f t ≤ t := div_le_self ht.le
    (Real.one_le_rpow (by linarith [sq_nonneg t]) (by norm_num))
  unfold linkBound
  exact ⟨div_pos (f_pos ht) (by positivity),
    (div_lt_iff₀ (by positivity : 0 < 4 * finish α t)).mpr (by linarith)⟩

variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [Nontrivial E]
  {I : Type*} {marks : I → Mark E} {paths : ∀ i, Angular (marks i)}

/-- One fixed start and rate work for the entire half-open range of link radii.
    The scale can then be made arbitrarily small, separately for each c and k. -/
theorem simultaneous_small_links [Finite I] (hd : finrank ℝ E = finrank ℝ V + 1)
    (hm : 2 ≤ finrank ℝ V) (hp : ∀ i, Positive (paths i) V) :
    ∃ t α : ℝ, 0 < t ∧ 0 < α ∧ 0 < linkBound t α ∧ linkBound t α < 1/4 ∧
      ∀ c : ℝ, 0 < c → c ≤ linkBound t α →
      ∀ k : ℝ, 1 < k → ∀ δ : ℝ, 0 < δ → ∃ b : Schedule,
        b.start = t ∧ b.rate = α ∧ b.c = c ∧ b.k = k ∧
          b.scale < δ ∧ ∀ i, Certified (paths i) V b := by
  haveI : Nontrivial V := Module.finrank_pos_iff.mp (by omega : 0 < finrank ℝ V)
  have hr : 1 < Module.rank ℝ V := by
    rw [← Module.finrank_eq_rank]
    exact_mod_cast (show 1 < finrank ℝ V from hm)
  obtain ⟨κ,K,hκ,hK,h⟩ := family_bounds hp
  obtain ⟨t,α,_,u⟩ := Band.choose hκ hK
  obtain ⟨hl,hu⟩ := linkBound_range u.tpos u.slow
  refine ⟨t,α,u.tpos,u.slow,hl,hu,?_⟩
  intro c hc hcl k hk δ hδ
  have hT := u.Tpos
  have hct := (le_div_iff₀ (by positivity : 0 < 4 * finish α t)).mp hcl
  have hclose : c * finish α t ≤ f t / 4 := by linarith only [hct]
  have g : Band.Settings κ K t α c :=
    ⟨hκ,hK,u.start,u.start',u.slow,u.small,u.mixed,hc,
      by linarith only [hcl,hu],by linarith only [hclose,f_pos u.tpos]⟩
  obtain ⟨a,ha,had,hs,hw⟩ := g.scales hk hδ
  let b : Schedule := ⟨k,a,α,t,c,zero_lt_one.trans hk,ha,g.slow,g.tpos,
    hc.le,g.c_lt,hs.trans (by norm_num)⟩
  have ready : ChosenDouble.Ready κ K b :=
    ⟨hk,g,hs,fun s hss => hw s hss.1 hss.2⟩
  exact ⟨b,rfl,rfl,rfl,rfl,had,fun i => (h i).certified hd hr ready⟩

/-- The finite-family form of Proposition 2, with a prescribed link. -/
theorem finite_small_links [Finite I] (hd : finrank ℝ E = finrank ℝ V + 1)
    (hm : 2 ≤ finrank ℝ V) (hp : ∀ i, Positive (paths i) V) :
    ∃ t α : ℝ, 0 < t ∧ 0 < α ∧ 0 < linkBound t α ∧ linkBound t α < 1/4 ∧
    ∀ c : ℝ, 0 < c → c ≤ linkBound t α → ∃ s : Parameter → Schedule,
    (∀ k, (s k).k = k.val ∧ (s k).c = c ∧ (s k).scale < k.val - 1 ∧
      ∀ i, Certified (paths i) V (s k) ∧ Intrinsic (paths i) (s k) (π / k.val) ∧
        intrinsicMeasure (finrank ℝ E) (Actual (paths i) (s k)) < ⊤) ∧
    ∀ a : ℕ → Parameter, (∀ n, (a n).val < 2) →
      Tendsto (fun n => (a n).val) atTop (𝓝 1) →
      Common paths V (s ∘ a) c (finish α t) := by
  obtain ⟨t,α,ht,ha,hl,hu,make⟩ :=
    simultaneous_small_links (marks := marks) (paths := paths) hd hm hp
  refine ⟨t,α,ht,ha,hl,hu,?_⟩
  intro c hc hcl
  have hc' : c < 1/2 := by linarith only [hcl,hu]
  have hb := make c hc hcl
  choose s h₁ h₂ h₃ h₄ h₅ hv using fun k : Parameter =>
    hb k.val k.property (k.val - 1) (sub_pos.mpr k.property)
  refine ⟨s,?_,?_⟩
  · intro k
    refine ⟨h₄ k,h₃ k,h₅ k,fun i => ⟨hv k i,?_,actual_finite _ _⟩⟩
    rw [← h₄ k]
    exact (hv k i).1.distance
  · intro a h2 hv'
    refine ⟨hc,hc',ht.trans (CapProfile.finish_gt_start ha ht),fun n => h₃ (a n),
      ?_,?_,?_,?_,?_,fun n i => hv (a n) i⟩
    · intro n
      simp only [Function.comp_apply, Schedule.T,h₁,h₂]
    · intro n
      simp only [Function.comp_apply,h₄]
      exact (a n).property
    · intro n
      simpa only [Function.comp_apply,h₄] using h2 n
    · simpa only [Function.comp_apply,h₄] using hv'
    · have h0 : Tendsto (fun n => (a n).val - 1) atTop (𝓝 0) := by
        simpa using hv'.sub_const 1
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
        (fun n => (s (a n)).ha.le) (fun n => (h₅ (a n)).le)

end Radius

/-- The geometric statement of Theorem B on the 28 marked doubles.
    Once c is prescribed, v works for every diameter sequence and every index. -/
theorem prescription_small_links :
    ∃ (p : RefPaths) (t α : ℝ), (∀ i, Positive (p i) Six) ∧
      0 < t ∧ 0 < α ∧ 0 < linkBound t α ∧ linkBound t α < 1/4 ∧
      ∀ c : ℝ, 0 < c → c ≤ linkBound t α → ∃ v : ℝ, 0 < v ∧
      ∀ D : ℕ → ℝ, (∀ n, π/2 < D n ∧ D n < π) →
        Tendsto D atTop (𝓝 π) →
        ∃ (b : ℕ → Schedule)
          (h : Common (marks := fun i : Fin 28 => power dpr i.val) p Six b c (CapProfile.finish α t)),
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

  obtain ⟨t,α,ht,ha,hlow,hup,allLinks⟩ :=
    simultaneous_small_links (marks := fun i : Fin 28 => power dpr i.val)
      (paths := p) dim7 dim2 hp
  refine ⟨p,t,α,hp,ht,ha,hlow,hup,?_⟩
  intro c hc hcl
  have hc' : c < 1/2 := by linarith only [hcl,hup]
  have make := allLinks c hc hcl
  let T := CapProfile.finish α t
  have ht' : 0 < T := ht.trans (CapProfile.finish_gt_start ha ht)
  obtain ⟨d,hd,bandok⟩ := referee_band hc (by linarith) ht'
  have hg : 0 < π/4 := by positivity
  have hs : π/4 < π/2 := by linarith [pi_pos]
  obtain ⟨v,hv,vol⟩ := uniform_image_floor (annulus_nonempty (E := Space) hg hs)
    (annulusLip_pos hc)
  refine ⟨v,hv,?_⟩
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
      exact bandok _ _ (hk n) (hl n).le (b n).ha (lt_min_iff.mp (h₅ n)).2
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
  obtain ⟨p,t,α,hp,_,_,hl,hu,h⟩ := prescription_small_links
  obtain ⟨v,hv,hv'⟩ := h (linkBound t α) hl le_rfl
  exact ⟨p,linkBound t α,CapProfile.finish α t,v,hl,by linarith only [hu],hv,hp,hv'⟩

#print axioms linkBound_range
#print axioms simultaneous_small_links
#print axioms finite_small_links
#print axioms prescription_small_links
#print axioms refereed_generator
#print axioms referee_same_limit
#print axioms refereed_prescription
end Diameter.Paper
