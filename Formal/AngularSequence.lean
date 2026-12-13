import Formal.AngularFamily
import Formal.BandLimit

/-!
# A common sequence for finitely many distinct smooth markings

The diameter tends to π from below and is always strictly greater than
π/2. The same link scale controls the entire sequence on each fixed band.
-/
noncomputable section
open Real Filter Topology Set Module
open scoped RealInnerProductSpace ContDiff
namespace Diameter.AngularProof
open MarkedDouble BandLimit
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ E]
  [FiniteDimensional ℝ V] [Nontrivial E] {I : Type*} {marks : I → Mark E}
  {paths : ∀ i, Angular (marks i)}

/-- Every member of the family has the same cap geometry at each step. -/
structure Common (paths : ∀ i, Angular (marks i)) (V : Type) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (b : ℕ → Schedule) (c T : ℝ) : Prop where
  positive : 0 < c
  small : c < 1/2
  threshold : 0 < T
  fixed_c : ∀ n, (b n).c = c
  fixed_T : ∀ n, (b n).T = T
  k_gt : ∀ n, 1 < (b n).k
  k_lt : ∀ n, (b n).k < 2
  k_limit : Tendsto (fun n => (b n).k) atTop (𝓝 1)
  scale_limit : Tendsto (fun n => (b n).scale) atTop (𝓝 0)
  verified : ∀ n i, Certified (paths i) V (b n)

theorem common_sequence [Finite I] (hd : finrank ℝ E = finrank ℝ V + 1)
    (hm : 2 ≤ finrank ℝ V) (hp : ∀ i, Positive (paths i) V) :
    ∃ (b : ℕ → Schedule) (c T : ℝ), Common paths V b c T := by
  obtain ⟨t₀,α,c,ht,hα,hc,hc',hb⟩ := simultaneous hd hm hp
  let δ : ℕ → ℝ := fun n => 1 / ((n:ℝ) + 1) / 2
  have hδ (n : ℕ) : 0 < δ n := by unfold δ; positivity
  have hδ' : Tendsto δ atTop (𝓝 0) := by
    simpa [δ] using tendsto_one_div_add_atTop_nhds_zero_nat.div_const (2:ℝ)
  choose b ht' hα' hq hk ha hv using fun n : ℕ =>
    hb (1+δ n) (by linarith [hδ n]) (δ n) (hδ n)
  refine ⟨b,c,CapProfile.finish α t₀,hc,hc',ht.trans (CapProfile.finish_gt_start hα ht),hq,
    ?_,?_,?_,?_,?_,hv⟩
  · intro n
    rw [Schedule.T,ht',hα']
  · intro n
    rw [hk]
    exact lt_add_of_pos_right 1 (hδ n)
  · intro n
    rw [hk]
    have h : (1:ℝ) / ((n:ℝ) + 1) ≤ 1 := by
      rw [div_le_iff₀ (by positivity : (0:ℝ) < n+1)]
      linarith [(Nat.cast_nonneg (α := ℝ) n)]
    unfold δ
    linarith
  · simp_rw [hk]
    simpa [δ] using hδ'.const_add 1
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hδ'
      (fun n => (b n).ha.le) (fun n => (ha n).le)

variable {b : ℕ → Schedule} {c T : ℝ} (h : Common paths V b c T)
include h

omit [FiniteDimensional ℝ V] in
theorem Common.diameters :
    (∀ n, π/2 < (b n).L ∧ (b n).L < π) ∧ Tendsto (fun n => (b n).L) atTop (𝓝 π) := by
  refine ⟨fun n => ⟨div_lt_div_of_pos_left pi_pos (b n).hk (h.k_lt n),?_⟩,?_⟩
  · exact div_lt_self pi_pos (h.k_gt n)
  · simpa [Schedule.L] using (tendsto_const_nhds (x := π)).div h.k_limit one_ne_zero

omit [FiniteDimensional ℝ V] in
theorem Common.fits {γ ε : ℝ} (hγ : 0 < γ) (hγ' : γ < π/2) (he : 0 < ε) :
    ∀ᶠ n in atTop, Fits c (b n).k (b n).scale T γ ε :=
  eventually_fits T h.positive (by linarith [h.small]) hγ hγ' he h.k_limit h.scale_limit
    (fun n => (h.k_gt n).le) (fun n => (b n).ha)

#print axioms common_sequence
#print axioms Common.diameters
#print axioms Common.fits
end Diameter.AngularProof
