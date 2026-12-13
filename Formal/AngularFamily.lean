import Formal.AngularIndependent

/-!
# A single schedule simultaneously valid for a finite family of marks

The family is allowed to have distinct metrics, distinct endpoint marks,
and distinct angular connections. The constants are chosen before the
target diameter, with no dependence on the shrinking parameter.
-/
noncomputable section
open Real Filter Topology Set Module Bundle Manifold
open scoped RealInnerProductSpace ContDiff
namespace Diameter.AngularProof
open MarkedDouble PathConstants ChosenDouble ExplicitDisk
open CoveredPath (angular)
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] {m : Mark E} {κ K : ℝ}

def Bounds (g : Angular m) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (κ K : ℝ) : Prop :=
  ∀ p : SpherePath E, ∀ i : V →L[ℝ] E, (p,i) ∈ Frames g V →
    Band.Angular (angular g (position p) i) (frameC g p i) (frameB g p i) 0 p.1.val κ K

theorem Bounds.mono {g : Angular m} (h : Bounds g V κ K) {κ' K' : ℝ}
    (hk : κ' ≤ κ) (hK : K ≤ K') : Bounds g V κ' K' := by
  intro p i hi
  have hg := h p i hi
  obtain ⟨L,hL,hn⟩ := hg.space
  exact ⟨hg.regular,hg.normal,fun X Y ho => hk.trans (hg.lower X Y ho),
    hg.shape.trans hK,hg.time.trans hK,L,hL.trans hK,hn⟩

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [Nontrivial E]
    {I : Type*} {marks : I → Mark E} {paths : ∀ i, Angular (marks i)}

omit [Nontrivial E] in
theorem family_bounds [Nontrivial V] [Finite I] (hp : ∀ i, Positive (paths i) V) :
    ∃ κ K : ℝ, 0 < κ ∧ 0 ≤ K ∧ ∀ i, Bounds (paths i) V κ K := by
  classical
  letI := Fintype.ofFinite I
  have hall (s : Finset I) :
      ∃ κ K : ℝ, 0 < κ ∧ 0 ≤ K ∧ ∀ i ∈ s, Bounds (paths i) V κ K := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,0,one_pos,le_rfl,by simp⟩
    | @insert i s _ ih =>
      obtain ⟨κ,K,hκ,hK,hs⟩ := ih
      let g := paths i
      have hc : ∀ z ∈ Frames g V ×ˢ tests V, 0 < curvature (C g) z :=
        fun z hz => hp i _ _ hz.1.1 hz.1.2 _ _ hz.2
      obtain ⟨κ',K',hκ',hK',hb⟩ := uniform_bounds g (C_smooth g V) (B_smooth g V)
        (fun _ hz => frame_regular hz) hc
      have hi : Bounds (paths i) V κ' K' := fun p j ht => hb (p,j) ht
      refine ⟨min κ κ',max K K',lt_min hκ hκ',le_max_of_le_right hK',?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact hi.mono (min_le_right _ _) (le_max_right _ _)
      · exact (hs j hj).mono (min_le_left _ _) (le_max_left _ _)
  obtain ⟨κ,K,hκ,hK,h⟩ := hall Finset.univ
  exact ⟨κ,K,hκ,hK,fun i => h i (Finset.mem_univ _)⟩

def Certified (g : Angular m) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (b : Schedule) : Prop :=
  Verified g V b b.L ∧
    (letI := charts b.length_pos m
     letI := manifold b.length_pos m
     AllIndependent (metric g b))

theorem Bounds.certified [Nontrivial V] {g : Angular m} {b : Schedule}
    (h : Bounds g V κ K) (hd : finrank ℝ E = finrank ℝ V + 1)
    (hr : 1 < Module.rank ℝ V) (r : Ready κ K b) : Certified g V b := by
  have hv : Verified g V b b.L :=
    ⟨north_formula g b,south_formula g b,polar_germs g b,
      ExplicitDisk.metric_polar g b,⟨fun s hs => on_level hd hr r hs (frameC g) (frameB g) h,
      fun _ _ h => r.poles h⟩,ExplicitDisk.diameter g b⟩
  exact ⟨hv,all_independent hv⟩

theorem simultaneous [Finite I] (hd : finrank ℝ E = finrank ℝ V + 1)
    (hm : 2 ≤ finrank ℝ V) (hp : ∀ i, Positive (paths i) V) :
    ∃ t₀ α c : ℝ, 0 < t₀ ∧ 0 < α ∧ 0 < c ∧ c < 1/2 ∧
      ∀ k : ℝ, 1 < k → ∀ δ : ℝ, 0 < δ → ∃ b : Schedule,
        b.start = t₀ ∧ b.rate = α ∧ b.c = c ∧ b.k = k ∧
          b.scale < δ ∧ ∀ i, Certified (paths i) V b := by
  haveI : Nontrivial V := Module.finrank_pos_iff.mp (by omega : 0 < finrank ℝ V)
  have hr : 1 < Module.rank ℝ V := by
    rw [← Module.finrank_eq_rank]
    exact_mod_cast (show 1 < finrank ℝ V from hm)
  obtain ⟨κ,K,hκ,hK,h⟩ := family_bounds hp
  obtain ⟨t₀,α,c,h₁,h₂,h₃,h₄,hb⟩ := ChosenDouble.choices hκ hK
  refine ⟨t₀,α,c,h₁,h₂,h₃,h₄,?_⟩
  intro k hk δ hδ
  obtain ⟨b,r,h₅,h₆,h₇,h₈,h₉⟩ := hb k hk δ hδ
  exact ⟨b,h₅,h₆,h₇,h₈,h₉,fun i => (h i).certified hd hr r⟩

#print axioms family_bounds
#print axioms simultaneous
end Diameter.AngularProof
