import Formal.AngularBand

/-!
# The graph correspondence in the final angular label

The model is a topological suspension of length π. The map includes the
specified marking on every sphere and sends both collapsed endpoints to
their counterparts. It is a bijection of all points, even in the caps.
-/
noncomputable section
open Real Filter Topology Set Module
open scoped RealInnerProductSpace ContDiff
namespace Diameter.AngularProof
open MarkedDouble BandLimit
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : Mark E} {a D D' : ℝ}

def resize (ha : 0 < a) (h : a*D = D') (x : Double E D) : Double E D' :=
  ⟨(a*x.val.1,a^2 • x.val.2),by
    refine ⟨⟨mul_nonneg ha.le x.property.1.1,
      (mul_le_mul_of_nonneg_left x.property.1.2 ha.le).trans_eq h⟩,?_⟩
    dsimp only
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),x.property.2]
    have hr := congrArg (fun r : ℝ => a*x.val.1 * (r - a*x.val.1)) h
    exact Eq.trans (by dsimp; ring) hr⟩

theorem resize_inverse (ha : 0 < a) (h : a*D = D') (x : Double E D) :
    resize (inv_pos.mpr ha) (show a⁻¹*D' = D by rw [← h,inv_mul_cancel_left₀ ha.ne'])
      (resize ha h x) = x := by
  apply Subtype.ext
  change (a⁻¹*(a*x.val.1),(a⁻¹)^2 • (a^2 • x.val.2)) = x.val
  rw [inv_mul_cancel_left₀ ha.ne',inv_pow,inv_smul_smul₀ (pow_ne_zero 2 ha.ne')]

def magnify (ha : 0 < a) (h : a*D = D') : Double E D ≃ Double E D' where
  toFun := resize ha h
  invFun := resize (inv_pos.mpr ha) (show a⁻¹*D' = D by rw [← h,inv_mul_cancel_left₀ ha.ne'])
  left_inv := resize_inverse ha h
  right_inv y := by
    apply Subtype.ext
    change (a*(a⁻¹*y.val.1),a^2 • ((a⁻¹)^2 • y.val.2)) = y.val
    rw [mul_inv_cancel_left₀ ha.ne',inv_pow,smul_inv_smul₀ (pow_ne_zero 2 ha.ne')]

def relabel (m : Mark E) (D : ℝ) (x : Double E D) : Double E D :=
  ⟨(x.val.1,cone m x.val.2),x.property.1,(norm_cone m _).trans x.property.2⟩

theorem relabel_inverse (m : Mark E) (D : ℝ) (x : Double E D) :
    relabel m.symm D (relabel m D x) = x := by
  apply Subtype.ext
  simp [relabel,cone_inv]

def relabeling (m : Mark E) (D : ℝ) : Double E D ≃ Double E D where
  toFun := relabel m D
  invFun := relabel m.symm D
  left_inv := relabel_inverse m D
  right_inv := relabel_inverse m.symm D

def correspondence (g : Angular m) (b : Schedule) : Actual g b ≃ Double E π :=
  (relabeling m b.L).trans (magnify b.hk (mul_div_cancel₀ π b.hk.ne'))

variable [FiniteDimensional ℝ E] [Nontrivial E] (g : Angular m) (b : Schedule)

theorem angle_match (hk : 1 < b.k) (x : Actual g b) :
    level (correspondence g b x) = (actualPolar g b hk).angle x := rfl

omit [FiniteDimensional ℝ E] [Nontrivial E] in
theorem marking_match (r : Icc 0 b.L) (x : UnitSphere E) :
    correspondence g b (collapse b.L (r,x)) =
      collapse π (⟨b.k*r.val,⟨mul_nonneg b.hk.le r.property.1,
        (mul_le_mul_of_nonneg_left r.property.2 b.hk.le).trans_eq
          (mul_div_cancel₀ π b.hk.ne')⟩⟩,
        ⟨m.σ x.val,mem_sphere_zero_iff_norm.mpr (m.norm_σ _ (unit_norm x))⟩) := by
  apply Subtype.ext
  change (b.k*r.val,b.k^2 • cone m ((r.val*(b.L-r.val)) • x.val)) =
    (b.k*r.val,(b.k*r.val*(π-b.k*r.val)) • m.σ x.val)
  rw [cone_ray m (mul_nonneg r.property.1 (sub_nonneg.mpr r.property.2)) (unit_norm x),smul_smul]
  have h : b.k ^2 * (r.val*(b.L-r.val)) = b.k*r.val*(π-b.k*r.val) := by
    change b.k ^2 * (r.val*(π / b.k-r.val)) = _
    have hk := b.hk
    field_simp
  rw [h]

#print axioms angle_match
#print axioms marking_match
end Diameter.AngularProof
