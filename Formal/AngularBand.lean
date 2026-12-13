import Formal.AngularIndependent
import Formal.BandLimit

/-!
# Actual marked metrics in the angle coordinates of the comparison theorem

The polar metric space is the given intrinsic metric of the marked double.
The computation on the regular band uses the south label, so it includes
the tangent cancellation of the nontrivial endpoint marking.
-/
noncomputable section
open Real Filter Topology Set Module Bundle Manifold
open scoped RealInnerProductSpace ContDiff
namespace Diameter.AngularProof
open MarkedDouble ExplicitDisk BandLimit
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : Mark E} (g : Angular m) (b : Schedule)

def southAngle (b : Schedule) (θ : ℝ) : ℝ := b.L - θ / b.k

theorem south_band {θ : ℝ} (ht : θ ∈ roundRegion b.k b.scale b.T)
    {x X Y : E} (hx : ‖x‖ = 1) (hX : ⟪x,X⟫ = 0) (hY : ⟪x,Y⟫ = 0) (a d : ℝ) :
    let r := southAngle b θ
    S g b (r • x) ((-a / b.k) • x + r • X) ((-d / b.k) • x + r • Y) =
      (a / b.k) * (d / b.k) + radius b.c b.k b.scale θ ^ 2 * ⟪X,Y⟫ := by
  have hs : θ / b.k ∈ Ioo 0 b.L :=
    ⟨div_pos ht.1.1 b.hk,(div_lt_div_iff_of_pos_right b.hk).mpr ht.1.2⟩
  have hr : southAngle b θ ∈ Ioo 0 b.L :=
    ⟨sub_pos.mpr hs.2,sub_lt_self _ hs.1⟩
  have hf : θ / b.k ∈ b.finalRegion := Or.inl ht.2
  dsimp only
  rw [south_formula g b _ hr _ hx _ _ _ _ hX hY,Angular.tensor]
  simp only [southAngle,sub_sub_cancel,Angular.slice,b.frozen hf,neg_div,neg_neg]
  rw [g.last (m.τ x) (fderiv ℝ m.τ x X) (fderiv ℝ m.τ x Y) (m.norm_τ _ hx)
    (m.symm.tangent hx hX) (m.symm.tangent hx hY), tangent_inverse m hx hX,
    tangent_inverse m hx hY]
  rfl

/-- Pointwise length of the coordinate velocity in the global metric
read in south disk coordinates. This holds throughout the regular band. -/
theorem south_speed {θ : ℝ} (ht : θ ∈ roundRegion b.k b.scale b.T)
    {x X : E} (hx : ‖x‖ = 1) (hX : ⟪x,X⟫ = 0) (a : ℝ) :
    let r := southAngle b θ
    let v := (-a / b.k) • x + r • X
    Real.sqrt (S g b (r • x) v v) =
      speed (1/b.k) (radius b.c b.k b.scale θ) a ‖X‖ := by
  dsimp only
  rw [south_band g b ht hx hX hX,real_inner_self_eq_norm_sq,speed]
  congr 1
  ring

/-- Distinct marked intrinsic metrics on the same topological model
must have distinct metric space instances in a GH comparison. -/
def Actual (_g : Angular m) (b : Schedule) := Double E b.L

variable [FiniteDimensional ℝ E] [Nontrivial E]

instance actualMetric : MetricSpace (Actual g b) := geometry g b
instance actualCompact : CompactSpace (Actual g b) := MarkedDouble.compact b.L
omit [FiniteDimensional ℝ E] in
instance actualNonempty : Nonempty (Actual g b) := ⟨(polar E b.length_pos).N⟩

def actualPolar (hk : 1 < b.k) : Polar (Actual g b) where
  angle x := b.k * level (show Double E b.L from x)
  scale := 1 / b.k
  N := (polar E b.length_pos).N
  S := (polar E b.length_pos).S
  pos := one_div_pos.mpr b.hk
  le_one := (div_le_iff₀ b.hk).mpr (by simpa using hk.le)
  north x := by
    change _ = 1 / b.k * (b.k * level (show Double E b.L from x))
    rw [one_div,inv_mul_cancel_left₀ b.hk.ne']
    exact (pole_distances g b x).1
  south x := by
    refine (pole_distances g b x).2.trans ?_
    rw [mul_sub,one_div,inv_mul_cancel_left₀ b.hk.ne']
    exact congrArg (fun z : ℝ => z - level (show Double E b.L from x)) (show b.L = b.k⁻¹ * π by rw [Schedule.L,div_eq_mul_inv,mul_comm])

#print axioms south_band
#print axioms south_speed
#print axioms actualPolar
end Diameter.AngularProof
