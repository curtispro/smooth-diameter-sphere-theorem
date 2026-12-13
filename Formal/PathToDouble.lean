import Formal.ChosenDouble
import Formal.PathConstants

/-!
# From a compact path to the marked double's local curvature estimates

We use a single sphere in an ambient inner product space E. The chart
space V at any point may vary. No global choice of an orthonormal frame
is needed. The inputs connecting the angular tensor functions to a
coordinate chart are isolated in Chart. No curvature lower bound or
operator norm bound is among those inputs.
-/
noncomputable section
open Real Filter Topology Set Module
open scoped RealInnerProductSpace ContDiff
namespace Diameter.PathToDouble
open MarkedDouble PathConstants ChosenDouble
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {m : Mark E} (g : Angular m)

def h (p : SpherePath E) := g.h p.1.val p.2.val

theorem continuous : Continuous (h g) := by
  have H : Continuous (fun z : SpherePath E => (z.1.val,z.2.val)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)
  apply continuous_iff_continuousAt.mpr
  intro z
  have hn : ‖z.2.val‖ = 1 := by simp
  exact ContinuousAt.comp (f := fun z : SpherePath E => (z.1.val,z.2.val)) (g := Function.uncurry g.h) (x := z) (g.smooth z.1.val z.2.val hn).continuousAt H.continuousAt

theorem positive (p : SpherePath E) (y : E) (hy : ⟪position p,y⟫ = 0) (hn : ‖y‖ = 1) :
    0 < h g p y y := by
  have hp : ‖p.2.val‖ = 1 := by simp
  exact g.positive _ _ _ hp hy (norm_ne_zero_iff.mp (by rw [hn]; norm_num))

structure Family where
  Q : SpherePath E × E × E → ℝ
  B : SpherePath E → E → E
  D : SpherePath E → E → E
  L : SpherePath E → E → E → E
  operators : Operators position (h g) Q B D L

variable {g}
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- At z the angular chart is centered at the chosen position. The
coefficient and derivative data here concern h, not the radial metric.
endpoint uses only the angular curvature of the two endpoint tensors. -/
structure Chart (A : Family g) (z : ℝ) (H : ℝ × V → SliceChart.Form V)
    (C : ℝ × V → SliceChart.Coeff V) (B : ℝ × V → SliceChart.Endo V) (x : V) where
  p : SpherePath E
  time : p.1.val = z
  i : V → E
  L : SliceChart.Coeff V
  regular : SliceChart.Regular H C B (z,x)
  metric : ∀ X Y, H (z,x) X Y = h g p (i X) (i Y)
  coeff : Realization position (h g) A.B A.D A.L p i (B (z,x))
    (deriv (fun t => B (t,x)) z) L
  angular : ∀ X Y, SliceChart.nabla C B (z,x) X Y = L X Y
  intrinsic : ∀ X Y : V, Orthonormal ℝ ![X,Y] →
    ⟪SliceChart.sliceCurvature C (z,x) X Y Y,X⟫ = A.Q (p,i X,i Y)
  endpoint : z = 0 ∨ z = 1 → ∀ X Y : V, Orthonormal ℝ ![X,Y] → A.Q (p,i X,i Y) = 1

def Local (A : Family g) (b : Schedule) : Prop :=
  (∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Nontrivial V],
    1 < Module.rank ℝ V → ∀ s ∈ Ioo 0 b.L,
      ∃ u : ℝ → ℝ, Matches g b s u ∧ u s ∈ Icc (0:ℝ) 1 ∧
        ∀ (H : ℝ × V → SliceChart.Form V) (C : ℝ × V → SliceChart.Coeff V)
          (B : ℝ × V → SliceChart.Endo V) (x : V), Chart A (u s) H C B x →
          Band.OnPlanes H C B s x b.w u 1) ∧
  ∀ X Y : E, Orthonormal ℝ ![X,Y] → 1 < PoleChart.curvature b.c b.k b.scale X Y Y X

/-- Common angular constants, the cap choice for each prescribed k,
and local curvature in all charts satisfying the angular identifications. -/
theorem parameters [ProperSpace E] (A : Family g) :
    ∃ t₀ α c : ℝ, 0 < t₀ ∧ 0 < α ∧ 0 < c ∧ c < 1/2 ∧
      ∀ k : ℝ, 1 < k → ∀ d : ℝ, 0 < d → ∃ b : Schedule,
        b.start = t₀ ∧ b.rate = α ∧ b.c = c ∧ b.k = k ∧ b.scale < d ∧ Local A b := by
  obtain ⟨κ,K,hκ,hK,bounds⟩ := sphere_path (continuous g) (positive g) A.operators
  obtain ⟨t₀,α,c,h₁,h₂,h₃,h₄,hb⟩ := choices hκ hK
  refine ⟨t₀,α,c,h₁,h₂,h₃,h₄,?_⟩
  intro k hk d hd
  obtain ⟨b,r,h₅,h₆,h₇,h₈,h₉⟩ := hb k hk d hd
  refine ⟨b,h₅,h₆,h₇,h₈,h₉,?_,fun _ _ h => r.poles h⟩
  intro V _ _ _ hr s hs
  obtain ⟨u,hm,hu,hc⟩ := r.cylinder g hs hr
  refine ⟨u,hm,hu,?_⟩
  intro H C B x t
  obtain ⟨hB,hD,hL,hQ⟩ := bounds t.p t.i _ _ _ t.coeff
  have he : ∀ X Y, H (u s,x) X Y = ⟪X,Y⟫ :=
    fun X Y => (t.metric X Y).trans (t.coeff.isometry X Y)
  refine hc H C B x ⟨t.regular,he,?_,hB,hD,t.L,hL,t.angular⟩ ?_
  · intro X Y hXY
    rw [t.intrinsic X Y hXY]
    exact hQ X Y (hXY.1 0) (hXY.1 1) (hXY.2 (show (0:Fin 2) ≠ 1 by decide))
  · intro hz
    exact ⟨t.regular,he,fun X Y hXY =>
      (t.intrinsic X Y hXY).trans (t.endpoint hz X Y hXY)⟩

theorem arbitrarily_close [ProperSpace E] (A : Family g) {η : ℝ} (he : 0 < η) :
    ∃ b : Schedule, Local A b ∧ b.scale < η ∧ π/2 < b.L ∧ π-η < b.L ∧ b.L < π := by
  obtain ⟨_,_,_,_,_,_,_,hb⟩ := parameters A
  obtain ⟨k,h₁,h₂,h₃,h₄⟩ := Sine.choose_k he
  obtain ⟨b,_,_,_,hk,hs,h⟩ := hb k h₁ η he
  refine ⟨b,h,hs,?_⟩
  rw [Schedule.L,hk]
  exact ⟨div_lt_div_of_pos_left pi_pos (zero_lt_one.trans h₁) h₂,h₃,h₄⟩

#print axioms parameters
#print axioms arbitrarily_close
end Diameter.PathToDouble
