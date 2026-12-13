import Formal.AngleSplice
import Formal.ProfileReturn
import Formal.Marking
import Formal.EntryBounds

/-!
# One global pair, one choice of parameters, and both scalar return paths

No curvature loss inequality or positivity of an angular profile is assumed
by the existence theorem. The cap conclusion is about algebraic curvature
data satisfying the explicit pointwise identities of EntryBounds.Components.
-/
noncomputable section
open Real Filter Topology
open scoped ContDiff RealInnerProductSpace
namespace Diameter.Splice
open North SouthProfile Return FourFrame

/-- The data common to the connection path and the return path. -/
structure Good (L ε A : ℝ) (f w : ℝ → ℝ) : Prop where
  room : π/2 < L
  smoothF : ContDiff ℝ ∞ f
  smoothW : ContDiff ℝ ∞ w
  south : ∃ h : ℝ, 0 < h ∧ h < R/2 ∧ ∀ s ∈ Set.Icc (L-R+h) L,
    f s = F L s ∧ w s = r ε A L s
  northPole : Pole f
  southPole : Pole (fun x => f (L-x))
  northEven : ∀ᶠ x in 𝓝 0, w (-x) = w x
  southEven : ∀ᶠ x in 𝓝 0, w (L- -x) = w (L-x)
  positive : ∀ s ∈ Set.Icc 0 L, 0 < w s
  interior : ∀ s ∈ Set.Ioo 0 L, Interior f s
  loss : ∀ s ∈ Set.Ioo 0 L, LossAt f w s

theorem construct {A c : ℝ} (hA : 0 < A) (hc : 0 < c) :
    ∃ ε L : ℝ, ∃ f w : ℝ → ℝ, 0 < ε ∧ ε < c ∧ ε < 1/4 ∧ ε*A < 1/4 ∧
      Good L ε A f w := by
  obtain ⟨C, hC, hb⟩ := cutoff_bound
  obtain ⟨δ, hδ, hδ', hsmall⟩ := choose_delta hA m_pos hC
  obtain ⟨hang, hrad⟩ := margins hA m_pos hC hδ hsmall
  obtain ⟨h, τ, hτ, hτh, hR, hδc, hsm, hn, hs, hint, hpole⟩ := choose_angle hδ hδ'
  let ℓ := length δ m
  let L := ℓ + R
  have hL : π/2 < L := by
    unfold L
    rw [add_comm]
    exact Marking.room δ
  have hτR : τ < R := by linarith [R_pos]
  have hδℓ : δ/2 < ℓ-τ := by change δ/2 < ℓ-h at hδc; linarith
  have ht : 0 < min c (min (1/4) (1/(4*A))) := by positivity
  obtain ⟨ε, he, hcap, h1, hA1, hlen⟩ := choose_epsilon ht hA m_pos
    (show 0 < L by linarith [Real.pi_pos])
  obtain ⟨hεc, hrest⟩ := lt_min_iff.mp hcap
  obtain ⟨he1, he2⟩ := lt_min_iff.mp hrest
  have heA : ε*A < 1/4 := by
    rw [lt_div_iff₀ (by positivity : 0 < 4*A)] at he2
    linarith
  let f := angle δ ℓ τ h
  let w := fiber δ ℓ τ ε A
  have eg : ∀ s : ℝ, s ≤ δ/2 → f =ᶠ[𝓝 s] profile δ := by
    intro s hx
    filter_upwards [gt_mem_nhds (hx.trans_lt hδc)] with x hx'
    exact hn x hx'.le
  have estimates := fun (s : ℝ) (hx : s ∈ Set.Icc 0 L) =>
    fiber_estimates (ℓ := ℓ) δ hτ hτR.le he hA he1 heA hlen hx.1 hx.2
  refine ⟨ε, L, f, w, he, hεc, he1, heA, hL, hsm, fiber_regular _ _ _ _ hτ, ?_,
    pole_germ (eg 0 (by positivity)) (pole_profile hδ), pole_south hpole,
    fiber_even_north hτ hδ _ _ _, fiber_even_south hτ hτR hδ hδℓ _ _,
    fun s hx => (estimates s hx).1, ?_, ?_⟩
  · refine ⟨h, hτ.trans hτh, hR, ?_⟩
    intro s hx
    have hleft : ℓ+h ≤ s := by simpa [L] using hx.1
    exact ⟨hs s ⟨hleft, hx.2⟩, fiber_south hτ hδ hδℓ ε A (by linarith) hx.2⟩
  · intro s hx
    obtain ⟨hf, hlo, hhi, hsecond⟩ := hint s hx
    exact ⟨hf, hsecond, abs_lt.mpr ⟨hlo, hhi.trans_lt (slope_lt_one hδ hf)⟩⟩
  · intro s hx
    obtain ⟨hf, hlo, hhi, hsecond⟩ := hint s hx
    obtain ⟨hr, hw, hwd, hw1, hdr⟩ := estimates s ⟨hx.1.le, hx.2.le⟩
    refine ⟨hf, hr, ?_, angular_interval hf hr hw
      (angular_loss hδ hf hr hw hwd hdr hang) hlo hhi, hw1⟩
    rcases le_or_gt s (δ/2) with hearly | hlate
    · have hz := eg s hearly
      have hfs : f s ≤ δ/2 := hz.self_of_nhds.trans_le ((profile_le δ hx.1.le).trans hearly)
      have hη := hb (s/δ) ⟨div_nonneg hx.1.le hδ.le,
        (div_le_iff₀ hδ).mpr (by linarith)⟩
      have hq : deriv (deriv w) s ≤ speed ε A m / δ * C := by
        rw [show w = fiber δ ℓ τ ε A from rfl, fiber_early ε A hτ hδℓ hearly]
        exact mul_le_mul_of_nonneg_left hη (div_nonneg (hw.trans hwd) hδ.le)
      have hgt := (speed_bounds he h1 hA hA1 m_pos m_le hlen).1
      have heq : -deriv (deriv f) s / f s = radial δ (f s) := by
        rw [hz.deriv.deriv_eq, hz.self_of_nhds, radial_identity δ hx.1.ne']
      rw [heq]
      exact radial_loss hδ hf hr hC hgt hdr (Or.inr ⟨hfs, hq⟩) hrad
    · have hneg := fiber_late hτ hτR.le hδ he hA heA hlate (ℓ := ℓ) hx.2.le
      rw [max_eq_right hneg, mul_zero, zero_div]
      exact div_pos (neg_pos.mpr hsecond) hf

/-- The same witnesses give both return deformations. -/
theorem Good.deform {A ε L : ℝ} {f w : ℝ → ℝ} (g : Good L ε A f w) :
    (∃ b : ℝ, 0 < b ∧ ∀ t ∈ Set.Icc (0:ℝ) 1,
      let v := path t w (fun _ => b)
      ContDiff ℝ ∞ v ∧ (∀ s ∈ Set.Icc 0 L, 0 < v s) ∧
      (∀ᶠ x in 𝓝 0, v (-x) = v x) ∧ (∀ᶠ x in 𝓝 0, v (L- -x) = v (L-x)) ∧
      ∀ s ∈ Set.Ioo 0 L, LossAt f v s) ∧
    (∀ t ∈ Set.Icc (0:ℝ) 1,
      let v := path t f (roundProfile L)
      Pole v ∧ Pole (fun x => v (L-x)) ∧ ∀ s ∈ Set.Ioo 0 L, Interior v s) := by
  have hL : 0 < L := by linarith [Real.pi_pos, g.room]
  exact ⟨flatten g.smoothW hL g.positive g.northEven g.southEven g.loss,
    fun _ ht => return_to_round g.smoothF hL ht.1 ht.2 g.northPole g.southPole g.interior⟩

/-- A common choice for the smooth functions and the full cap calculation.
The bound B is for the curvature of the connection, K for its covariant derivative. -/
theorem combined (B K : ℝ) :
    ∃ A ε L : ℝ, ∃ f w : ℝ → ℝ, 0 < A ∧ 0 < ε ∧ ε < 1/4 ∧ ε*A < 1/4 ∧
    Good L ε A f w ∧
    ∀ {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        [NormedAddCommGroup V] [InnerProductSpace ℝ V],
      ∀ (p : EntryBounds.Data E V) (J : Curv (E × V)),
        EntryBounds.Bounds p B K → EntryBounds.Components J p ε A → Symm J →
      ∀ (x y : E) (u v : V), ‖x‖^2+‖u‖^2 = 1 → ‖y‖^2+‖v‖^2 = 1 →
        ⟪x,y⟫ + ⟪u,v⟫ = 0 → 0 < sectionQ J (x,u) (y,v) := by
  obtain ⟨A,hA,hsm⟩ := EntryBounds.uniform.{0,0} B K
  obtain ⟨c,hc,h⟩ := (nhdsGT_basis (0:ℝ)).eventually_iff.mp hsm
  obtain ⟨ε, L, f, w, he, hec, he1, heA, hg⟩ := construct hA hc
  exact ⟨A, ε, L, f, w, hA, he, he1, heA, hg, (h ⟨he, hec⟩).2.2.2⟩

end Diameter.Splice
