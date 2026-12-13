import Formal.AngularMain

/-!
# Converting product coordinates to the actual preferred chart

At every regular point we give the change from the product chart to
north disk coordinates. We verify the differential is invertible and
the two metric expressions agree on a neighborhood. Every two-plane
in the preferred chart is obtained, with its full metric Gram determinant.
-/

noncomputable section
open Real Filter Topology Set Module Bundle Manifold
open scoped RealInnerProductSpace ContDiff
namespace Diameter.AngularProof
open MarkedDouble PathConstants ExplicitDisk
open CoveredPath (sphere sphere_smooth sphere_zero sphere_deriv)

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000

variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {m : Mark E} {g : Angular m} {b : Schedule}

namespace Panel
variable {p : SpherePath E} (t : Panel g V p) {s : ℝ}

def disk (z : ℝ × V) : E := z.1 • sphere (position p) t.i z.2

@[simp] theorem disk_zero (s : ℝ) : t.disk (s,0) = s • position p := by simp [disk]

theorem disk_smooth (s : ℝ) : ContDiffAt ℝ ∞ t.disk (s,0) :=
  contDiffAt_fst.smul ((sphere_smooth (position p) t.i).comp (s,0) contDiffAt_snd)

theorem disk_deriv (q : ℝ × V)
    (hd : DifferentiableAt ℝ (sphere (position p) t.i) q.2) (U : ℝ × V) :
    fderiv ℝ t.disk q U = U.1 • sphere (position p) t.i q.2 +
      q.1 • fderiv ℝ (sphere (position p) t.i) q.2 U.2 := by
  have hi := hasFDerivAt_id (𝕜 := ℝ) q
  have he := hi.fst.fun_smul (hd.hasFDerivAt.comp q hi.snd)
  rw [add_comm]
  exact DFunLike.congr_fun he.fderiv U

theorem disk_dcenter (s : ℝ) (U : ℝ × V) :
    fderiv ℝ t.disk (s,0) U = U.1 • position p + s • t.i U.2 := by
  rw [t.disk_deriv (s,0) (sphere_deriv _ _).differentiableAt, (sphere_deriv _ _).fderiv,
    sphere_zero]

theorem disk_bijective (hs : 0 < s) : Function.Bijective (fderiv ℝ t.disk (s,0)) := by
  have hp : ‖position p‖ = 1 := by simp [position]
  let inv : E → ℝ × V := fun W => (radial (s • position p) W,
    t.proj (angularPart (s • position p) W))
  constructor
  · apply Function.LeftInverse.injective (g := inv)
    intro U
    obtain ⟨ha,hb⟩ := ExplicitDisk.split hs hp (t.tangent U.2) U.1
    simp only [inv,t.disk_dcenter,ha,hb,t.left]
  · intro W
    let a := ⟪position p,W⟫
    let Z := W - a • position p
    have hz : ⟪position p,Z⟫ = 0 := by
      rw [show Z = _ from rfl, inner_sub_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hp,one_pow,mul_one]
      exact sub_self _
    refine ⟨(a,s⁻¹ • t.proj Z),?_⟩
    rw [t.disk_dcenter]
    simp only [map_smul,t.right _ hz, smul_inv_smul₀ hs.ne',Z,add_sub_cancel]

theorem disk_invertible [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]
    (hs : 0 < s) : (fderiv ℝ t.disk (s,0)).IsInvertible :=
  ⟨(LinearEquiv.ofBijective (fderiv ℝ t.disk (s,0)).toLinearMap
    (t.disk_bijective hs)).toContinuousLinearEquiv,rfl⟩

theorem disk_germ {u : ℝ → ℝ} (hs : s ∈ Ioo 0 b.L) (h : t.Germ b s u) :
    ∀ᶠ q in 𝓝 (s,(0:V)), ∀ U W : ℝ × V,
      SliceChart.metric (SliceChart.warp b.w u t.H) q U W =
        N g b (t.disk q) (fderiv ℝ t.disk q U) (fderiv ℝ t.disk q W) := by
  have hd := ((sphere_smooth (position p) t.i).of_le
    (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)
  have ht := continuousAt_snd (p := (s,(0:V)))
  filter_upwards [h, (continuousAt_fst (p := (s,(0:V)))).eventually (isOpen_Ioo.mem_nhds hs),
    ht.eventually (eventually_eventually_nhds.mpr t.unit), ht.eventually hd]
    with q hq hs' hu hd' U W
  have hd₀ := hd'.differentiableAt le_rfl
  rw [hq.2, t.product_deriv _ hd₀, t.product_deriv _ hd₀, t.disk_deriv _ hd₀, t.disk_deriv _ hd₀]
  exact (north_formula g b _ hs' _ hu.self_of_nhds _ _ _ _
    (RoundCheck.tangent hd₀ hu U.2) (RoundCheck.tangent hd₀ hu W.2)).symm

end Panel

theorem two_basis (P : Submodule ℝ E) (hP : finrank ℝ P = 2) :
    ∃ X Y : E, Submodule.span ℝ {X,Y} = P ∧ Orthonormal ℝ ![X,Y] := by
  letI : FiniteDimensional ℝ P := FiniteDimensional.of_finrank_pos (by rw [hP]; decide)
  let f := (stdOrthonormalBasis ℝ P).reindex (finCongr hP)
  let X : E := f 0
  let Y : E := f 1
  have hXY : Orthonormal ℝ ![X,Y] := Planes.angular_frame
    (f.orthonormal.1 0) (f.orthonormal.1 1) (f.orthonormal.2 (show (0:Fin 2) ≠ 1 by decide))
  refine ⟨X,Y,?_,hXY⟩
  apply Submodule.eq_of_le_of_finrank_eq
  · exact Submodule.span_le.mpr (Set.pair_subset_iff.mpr ⟨(f 0).property,(f 1).property⟩)
  · rw [hP]
    have hrange : Set.range ![X,Y] = {X,Y} := by
      ext p
      simp [or_comm]
    have hdim := finrank_span_eq_card hXY.linearIndependent
    rw [hrange] at hdim
    simpa using hdim

#print axioms Panel.disk_germ
#print axioms Panel.disk_invertible
#print axioms two_basis
end Diameter.AngularProof
