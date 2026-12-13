import Formal.BandGeometry
import Formal.MarkedDouble
import Formal.PoleChart

/-!
# Joint choice of witnesses for the double

The angular path is expressed on one fixed sphere. The open germ at
each regular level is either one endpoint metric or the moving warp.
The local conclusions refer to coordinate curvature, with hypotheses
only on the angular family, and include every plane in those coordinates.
-/
noncomputable section
open Real Filter Topology Set CapProfile Module
open scoped RealInnerProductSpace
namespace Diameter.ChosenDouble
open Band SliceChart MarkedDouble

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {κ K s k : ℝ} {m : Mark V} {b : Schedule}

structure Ready (κ K : ℝ) (b : Schedule) : Prop where
  kgt : 1 < b.k
  num : Settings κ K b.start b.rate b.c
  gap : b.k*b.scale*b.T < 1/8
  test : ∀ s ∈ Ioo 0 b.L, Sine.test (Blend.F b.c) b.k b.scale s

theorem choices (hk : 0 < κ) (hK : 0 ≤ K) :
    ∃ t₀ α c : ℝ, 0 < t₀ ∧ 0 < α ∧ 0 < c ∧ c < 1/2 ∧
    ∀ k : ℝ, 1 < k → ∀ d : ℝ, 0 < d →
      ∃ b : Schedule, Ready κ K b ∧ b.start = t₀ ∧ b.rate = α ∧
        b.c = c ∧ b.k = k ∧ b.scale < d := by
  obtain ⟨t₀,α,c,h⟩ := Band.choose hk hK
  refine ⟨t₀,α,c,h.tpos,h.slow,h.blend,h.blend',?_⟩
  intro k hkg d hd
  obtain ⟨a,ha,had,hs,hw⟩ := h.scales hkg hd
  let sch : Schedule := ⟨k,a,α,t₀,c,zero_lt_one.trans hkg,ha,h.slow,h.tpos,
    h.blend.le,h.c_lt,hs.trans (by norm_num)⟩
  exact ⟨sch,⟨hkg,h,hs,fun s hss => hw s hss.1 hss.2⟩,rfl,rfl,rfl,rfl,had⟩

theorem Ready.poles (r : Ready κ K b) {X Y : E} (hXY : Orthonormal ℝ ![X,Y]) :
    1 < PoleChart.curvature b.c b.k b.scale X Y Y X :=
  PoleChart.sectional_gt_one b.hc' r.kgt b.ha (hXY.1 0) (hXY.1 1)
    (hXY.2 (show (0:Fin 2) ≠ 1 by decide))

def Matches (g : MarkedDouble.Angular m) (b : Schedule) (s : ℝ) (u : ℝ → ℝ) : Prop :=
  ∀ᶠ r in 𝓝 s, ∀ y, g.slice b (r,y) = g.h (u r) y

/-- The actual germ, including both boundaries of the transition interval. -/
theorem cover (g : MarkedDouble.Angular m) (hs : s ∈ Ioo 0 b.L) :
    (∃ z : ℝ, (z = 0 ∨ z = 1) ∧ Matches g b s (fun _ => z)) ∨
    (b.t s ∈ Icc b.start b.T ∧ Matches g b s b.u) := by
  by_cases h : s ∈ b.finalRegion
  · left
    refine ⟨1,Or.inr rfl,?_⟩
    unfold Matches
    filter_upwards [b.final_open.mem_nhds h] with r hr
    intro y
    rw [MarkedDouble.Angular.slice, b.frozen hr]
  have he : s < b.L/2 := lt_of_not_ge (fun h' => h (b.second h'))
  have hu : b.t s ≤ b.T := le_of_not_gt (fun h' => h (Or.inl h'))
  by_cases h₀ : b.t s < b.start
  · left
    refine ⟨0,Or.inl rfl,?_⟩
    unfold Matches
    filter_upwards [isOpen_Ioo.mem_nhds hs,gt_mem_nhds he,
      b.smooth_t.continuous.continuousAt.eventually (gt_mem_nhds h₀)] with r hr he' h₁
    intro y
    rw [MarkedDouble.Angular.slice, g.before _ (b.early hr he'.le h₁.le)]
  · right
    refine ⟨⟨le_of_not_gt h₀,hu⟩,?_⟩
    unfold Matches
    filter_upwards [gt_mem_nhds he] with r hr
    exact g.uncapped b hr.le

/-- Local curvature above one for the true angular choice on every open
cylinder germ. Angular and Round are conditions on the unwarped metric,
its first-order Christoffel data and its intrinsic curvature, at one point. -/
theorem Ready.cylinder [Nontrivial E] (r : Ready κ K b)
    (g : MarkedDouble.Angular m) (hs : s ∈ Ioo 0 b.L)
    (hE : 1 < Module.rank ℝ E) :
    ∃ u : ℝ → ℝ, Matches g b s u ∧ u s ∈ Icc (0:ℝ) 1 ∧
      ∀ (H : ℝ × E → Form E) (C : ℝ × E → Coeff E) (B : ℝ × E → Endo E) (x : E),
        Band.Angular H C B x (u s) κ K →
        (u s = 0 ∨ u s = 1 → Round H C B x (u s)) →
        OnPlanes H C B s x b.w u 1 := by
  rcases cover g hs with ⟨z,hz,hg⟩ | ⟨ht,hg⟩
  · have hx : z ∈ Icc (0:ℝ) 1 := by rcases hz with rfl|rfl <;> simp
    refine ⟨fun _ => z,hg,hx,?_⟩
    intro H C B x _ h
    obtain ⟨hw,h₁,h₂⟩ := r.test _ hs
    exact round_all hE (h hz) b.smooth_w hw h₁ h₂
  · refine ⟨b.u,hg,r.num.window ht,?_⟩
    intro H C B x ha _
    have h := Settings.annulus hE r.num b.hk b.ha r.gap ht ha
    intro P hp
    obtain ⟨X,Y,hspan,hgram,hk⟩ := h P hp
    exact ⟨X,Y,hspan,hgram,lt_trans (show 1 < b.k^2 by nlinarith [r.kgt]) hk⟩

theorem near_pi (hk : 0 < κ) (hK : 0 ≤ K) {η : ℝ} (hη : 0 < η) :
    ∃ b : Schedule, Ready κ K b ∧ b.scale < η ∧ π/2 < b.L ∧ π-η < b.L ∧ b.L < π := by
  obtain ⟨_,_,_,_,_,_,_,hc⟩ := choices hk hK
  obtain ⟨k,hk₁,hk₂,hk₃,hk₄⟩ := Sine.choose_k hη
  obtain ⟨b,hb,_,_,_,he,hscale⟩ := hc k hk₁ η hη
  unfold Schedule.L at *
  refine ⟨b,hb,hscale,?_⟩
  rw [he]
  exact ⟨div_lt_div_of_pos_left Real.pi_pos (zero_lt_one.trans hk₁) hk₂,hk₃,hk₄⟩

theorem two_thirds (hk : 0 < κ) (hK : 0 ≤ K) :
    ∃ b : Schedule, Ready κ K b ∧ b.L = 2*π/3 ∧ π/2 < b.L := by
  obtain ⟨_,_,_,_,_,_,_,hc⟩ := choices hk hK
  obtain ⟨b,hb,_,_,_,he,_⟩ := hc (3/2) (by norm_num) 1 zero_lt_one
  refine ⟨b,hb,?_⟩
  rw [Schedule.L,he]
  constructor
  · ring
  · linarith [Real.pi_pos]

#print axioms choices
#print axioms Ready.poles
#print axioms Ready.cylinder
#print axioms near_pi
#print axioms two_thirds
end Diameter.ChosenDouble
