import Formal.EndCheckDerivative
import Formal.DirectMetric
import Formal.QuotCheckAtlas
import Formal.QuotCheckSlice

/-!
# Exact polar coefficients of the direct interpolation

In the new arclength coordinate the interpolated frame sends a meridian
velocity to the corresponding unit direction. It scales angular velocities
by precisely j. The two directions are orthogonal in the ambient metric,
so the pulled-back tensor equals the warped chart tensor on a neighborhood.
-/
noncomputable section
open Real Filter Topology Set
open scoped ContDiff RealInnerProductSpace
namespace Diameter.Stereo.Interior
open TwistMark TwistNorth DirectReturn
open QuotCheck (tensorCoord block)
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2400000
set_option maxRecDepth 4600

variable {L ε A u ρ : ℝ} {f w : ℝ → ℝ} {Z U : Space}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {z : V → Space} {p : ℝ × V}
variable (G : Splice.Good L ε A f w) (he : 0 < ε) (hu : u ∈ Icc (0:ℝ) 1)

private lemma cancel_speed {m k : ℝ} (hm : 0 < m) (hk : 0 < k)
    (ha : k = 1-u + u*m) (c : ℝ) :
    (1-u) * (m * (k⁻¹*c) * m⁻¹) + u * (m * (k⁻¹*c)) = c := by
  field_simp
  rw [ha]
  ring

include hu in
lemma frame (hr : ρ ∈ Ioo 0 L) (hZ : ‖Z‖ = 1) (hN : ⟪N,Z⟫ = 0)
    (ho : ⟪N,U⟫ = 0) (hz : ⟪Z,U⟫ = 0) (c : ℝ) :
    let θ := Marking.marking L ρ
    let m := deriv (Marking.marking L) ρ
    linearFrame (base G he) u (point θ Z)
        ((m * ((a L u ρ)⁻¹*c)) • direction θ Z + sin θ • U) =
      c • direction θ Z + j L f u ρ • U := by
  let θ := Marking.marking L ρ
  let m := deriv (Marking.marking L) ρ
  let k := m * ((a L u ρ)⁻¹*c)
  let R := direction θ Z
  let X := k • R + sin θ • U
  have hw : W G.room f (point θ Z) X = k • (m⁻¹ • R) + f (L-ρ) • U := by
    rw [show X = k • R + sin θ • U from rfl,map_add,map_smul]
    exact congrArg₂ (· + ·) (congrArg (k • ·) (axis_frame G hr hZ hN))
      (angular_frame G hr hZ hN ho hz)
  change (1-u) • W G.room f (point θ Z) X + u • X = c • R + j L f u ρ • U
  rw [hw]
  calc
    _ = ((1-u) * (k * m⁻¹) + u * k) • R + j L f u ρ • U := by
      change _ + u • (k • R + sin θ • U) =
        _ + ((1-u)*f (L-ρ) + u*sin θ) • U
      module
    _ = _ := by
      have hc : (1-u) * (k * m⁻¹) + u * k = c :=
        cancel_speed (Marking.marking_deriv_pos G.room ρ) (DirectReturn.a_pos G.room hu ρ) rfl c
      rw [hc]

lemma dψ (hL : π/2 < L) (hz : DifferentiableAt ℝ z p.2) (X : ℝ × V) :
    let r := rev hL hu p.1
    let θ := Marking.marking L r
    fderiv ℝ (ψ hL hu z) p X =
      (deriv (Marking.marking L) r * ((a L u r)⁻¹ * X.1)) • direction θ (z p.2)
      + sin θ • fderiv ℝ z p.2 X.2 := by
  have hr := (rev_deriv hL hu p.1).comp_hasFDerivAt p (hasFDerivAt_fst (𝕜 := ℝ) (p := p))
  have hd := hz.hasFDerivAt.comp p (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
  have he := dY L hr.differentiableAt hd.differentiableAt X
  rw [hr.fderiv,hd.fderiv] at he
  exact he

lemma framed (hr : rev G.room hu p.1 ∈ Ioo 0 L) (hz : DifferentiableAt ℝ z p.2)
    (hZ : ∀ᶠ v in 𝓝 p.2, ‖z v‖ = 1) (hN : ∀ᶠ v in 𝓝 p.2, ⟪N,z v⟫ = 0) (X : ℝ × V) :
    let θ := Marking.marking L (rev G.room hu p.1)
    linearFrame (base G he) u (ψ G.room hu z p) (fderiv ℝ (ψ G.room hu z) p X) =
      X.1 • direction θ (z p.2) + radius G.room hu f p.1 • fderiv ℝ z p.2 X.2 := by
  rw [dψ hu G.room hz]
  exact frame G he hu hr hZ.self_of_nhds hN.self_of_nhds (dN hz hN X.2) (dZ hz hZ X.2) X.1

private lemma pair {R A B : Space} (hr : ⟪R,R⟫ = 1) (ha : ⟪R,A⟫ = 0)
    (hb : ⟪R,B⟫ = 0) (r c d : ℝ) :
    ⟪c • R + r • A,d • R + r • B⟫ = c*d + r^2*⟪A,B⟫ := by
  have ha' : ⟪A,R⟫ = 0 := (real_inner_comm _ _).trans ha
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,hr,ha',hb]
  ring

theorem tensorCoord_point (hr : rev G.room hu p.1 ∈ Ioo 0 L) (hz : DifferentiableAt ℝ z p.2)
    (hZ : ∀ᶠ v in 𝓝 p.2, ‖z v‖ = 1) (hN : ∀ᶠ v in 𝓝 p.2, ⟪N,z v⟫ = 0) :
    tensorCoord (direct (base G he) u) (ψ G.room hu z) p =
      block (SliceChart.warp (radius G.room hu f) (fun _ => 0)
        (fun q : ℝ × V => (innerSL ℝ).bilinearComp (fderiv ℝ z q.2) (fderiv ℝ z q.2))) p := by
  apply ContinuousLinearMap.ext
  intro X
  apply ContinuousLinearMap.ext
  intro Y
  let θ := Marking.marking L (rev G.room hu p.1)
  change direct (base G he) u (ψ G.room hu z p) (fderiv ℝ (ψ G.room hu z) p X)
    (fderiv ℝ (ψ G.room hu z) p Y) =
    X.1*Y.1 + (radius G.room hu f p.1)^2 * ⟪fderiv ℝ z p.2 X.2,fderiv ℝ z p.2 Y.2⟫
  rw [direct_apply,framed G he hu hr hz hZ hN X,framed G he hu hr hz hZ hN Y]
  exact pair (ortho (θ := θ) hZ.self_of_nhds hN.self_of_nhds).2.1
    (tangent (dN hz hN X.2) (dZ hz hZ X.2)) (tangent (dN hz hN Y.2) (dZ hz hZ Y.2)) _ _ _

theorem tensorCoord_ψ
    (hz : ∀ᶠ v in 𝓝 (0:V), ContDiffAt ℝ ∞ z v ∧ ‖z v‖ = 1 ∧ ⟪N,z v⟫ = 0)
    (hρ : ρ ∈ Ioo 0 L) :
    tensorCoord (direct (base G he) u) (ψ G.room hu z) =ᶠ[𝓝 (arc L u ρ,(0:V))]
      block (SliceChart.warp (radius G.room hu f) (fun _ => 0)
        (fun q : ℝ × V => (innerSL ℝ).bilinearComp (fderiv ℝ z q.2) (fderiv ℝ z q.2))) := by
  have h₁ : Tendsto (fun p : ℝ × V => rev G.room hu p.1)
      (𝓝 (arc L u ρ,(0:V))) (𝓝 ρ) := by
    have h := ((rev_smooth G.room hu).continuous.comp
      (continuous_fst (Y := V))).continuousAt (x := (arc L u ρ,(0:V)))
    simpa only [ContinuousAt,Function.comp_apply,rev_arc] using h
  have h₂ : Tendsto (fun p : ℝ × V => p.2) (𝓝 (arc L u ρ,(0:V))) (𝓝 0) := continuousAt_snd
  filter_upwards [h₁.eventually (isOpen_Ioo.mem_nhds hρ),h₂.eventually
    (eventually_eventually_nhds.mpr hz)] with p hr hv
  exact tensorCoord_point G he hu hr (hv.self_of_nhds.1.differentiableAt (by simp))
    (hv.mono fun _ h => h.2.1) (hv.mono fun _ h => h.2.2)

#print axioms tensorCoord_ψ
end Diameter.Stereo.Interior
