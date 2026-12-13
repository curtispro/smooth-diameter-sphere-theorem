import Formal.BandScales

/-!
# A pointwise lower bound on the true (unrescaled) varying band

Shift both diagonal entries by k². The signed off-diagonal entry is
allowed either convention. The determinant proof covers radial, tangent,
and tilted planes with the same constants.
-/
noncomputable section
open scoped RealInnerProductSpace
namespace Diameter.Band
variable {κ K t₀ α c v w k p H : ℝ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {B D : E →L[ℝ] E} {L : E →L[ℝ] E →L[ℝ] E} {X Y : E}

def Aop (p α : ℝ) (B : E →L[ℝ] E) := p • (1 : E →L[ℝ] E) + α • B
def Rop (v k p H α : ℝ) (B D : E →L[ℝ] E) :=
  v^2 • (H • (1 : E →L[ℝ] E) + (α*(1-2*p)) • B - α^2 • (D+B^2)) +
    k^2 • Aop p α B
def cod (v α w : ℝ) (L : E →L[ℝ] E →L[ℝ] E) (X Y : E) :=
  (v*α/w)*(⟪L X Y,X⟫ - ⟪L Y X,X⟫)

theorem op_unit (h : ‖B‖ ≤ K) (hx : ‖X‖ = 1) :
    |⟪B X,X⟫| ≤ K := by
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [hx,mul_one]
  exact (B.le_opNorm X).trans (by rw [hx,mul_one]; exact h)

theorem Aop_inner (p α : ℝ) (B : E →L[ℝ] E) (hx : ‖X‖ = 1) :
    ⟪Aop p α B X,X⟫ = p + α*⟪B X,X⟫ := by
  simp [Aop,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hx]

theorem Settings.principal (g : Settings κ K t₀ α c) (z : Bounds κ k v w p H)
    (hB : ‖B‖ ≤ K) (hx : ‖X‖ = 1) :
    0 ≤ ⟪Aop p α B X,X⟫ ∧ ⟪Aop p α B X,X⟫ ≤ 2 := by
  rw [Aop_inner _ _ _ hx]
  have hh : α*K ≤ 1/16 := by
    have hK := g.bound
    linarith [g.small,show 0 ≤ α^2*(K+K^2) by positivity]
  obtain ⟨hm,hp⟩ := abs_le.mp (op_unit hB hx)
  exact ⟨by linarith [z.pmin,mul_le_mul_of_nonneg_left hm g.slow.le],
    by linarith [z.pmax,mul_le_mul_of_nonneg_left hp g.slow.le]⟩

theorem Settings.radial [Nontrivial E] (g : Settings κ K t₀ α c) (z : Bounds κ k v w p H)
    (hB : ‖B‖ ≤ K) (hD : ‖D‖ ≤ K) (hx : ‖X‖ = 1) :
    v^2/32 ≤ ⟪Rop v k p H α B D X,X⟫ - k^2 := by
  have hb : ‖D+B^2‖ ≤ K+K^2 :=
    (norm_add_le _ _).trans (add_le_add hD ((norm_pow_le B 2).trans
      (pow_le_pow_left₀ (norm_nonneg _) hB 2)))
  have hl := (abs_le.mp (op_unit hb hx)).2
  have hk := g.bound
  have hm : |α*(1-2*p)*⟪B X,X⟫| ≤ α*K := by
    rw [abs_mul,abs_mul,abs_of_pos g.slow]
    have hpu : |1-2*p| ≤ 1 := abs_le.mpr ⟨by linarith [z.pmax],by linarith [z.pmin]⟩
    exact mul_le_mul (mul_le_of_le_one_right g.slow.le hpu) (op_unit hB hx)
      (abs_nonneg _) g.slow.le
  have hlower : 1/16 ≤ H+α*(1-2*p)*⟪B X,X⟫ - α^2*⟪(D+B^2) X,X⟫ := by
    linarith only [z.radial, g.small, (abs_le.mp hm).1,
      mul_le_mul_of_nonneg_left hl (sq_nonneg α)]
  simp only [ContinuousLinearMap.add_apply,inner_add_left] at hlower
  have h₀ := (g.principal z hB hx).1
  unfold Rop
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, inner_add_left,
    inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hx, one_pow, mul_one]
  linarith only [z.rapid, mul_le_mul_of_nonneg_left hlower (sq_nonneg v),
    mul_nonneg (sq_nonneg k) h₀]

theorem Settings.tangent (g : Settings κ K t₀ α c) (z : Bounds κ k v w p H)
    (hB : ‖B‖ ≤ K) (hx : ‖X‖ = 1) (hy : ‖Y‖ = 1) {Q : ℝ} (hQ : κ ≤ Q) :
    κ/(2*w^2) ≤ Cap.tang Q w (v • Aop p α B) X Y - k^2 := by
  have hw := z.wpos
  have hk := g.lower
  obtain ⟨h₁,h₂⟩ := g.principal z hB hx
  obtain ⟨h₃,h₄⟩ := g.principal z hB hy
  have hs : ⟪Aop p α B X,X⟫ * ⟪Aop p α B Y,Y⟫ ≤ 4 :=
    le_trans (mul_le_mul h₂ h₄ h₃ (by norm_num)) (by norm_num)
  have ht : 16*v^2 ≤ κ/w^2 := (le_div_iff₀ (by positivity : 0 < w^2)).mpr
    (by linarith [z.thin])
  have hq := div_le_div_of_nonneg_right hQ (sq_nonneg w)
  have hl := div_nonneg hk.le (sq_nonneg w)
  unfold Cap.tang
  simp only [ContinuousLinearMap.smul_apply, real_inner_smul_left]
  rw [show κ/(2*w^2) = (κ/w^2)/2 by ring]
  linarith only [ht, z.rapid, hq, hl, sq_nonneg (v*⟪Aop p α B X,Y⟫),
    mul_le_mul_of_nonneg_left hs (sq_nonneg v)]

theorem tensor_unit (hL : ‖L‖ ≤ K) {Z : E} (hx : ‖X‖ = 1) (hy : ‖Y‖ = 1)
    (hz : ‖Z‖ = 1) : |⟪L X Y,Z⟫| ≤ K := by
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [hz,mul_one]
  refine ((L X).le_opNorm _).trans ?_
  rw [hy,mul_one]
  exact (L.le_opNorm X).trans (by rw [hx,mul_one]; exact hL)

theorem Settings.off_diagonal (g : Settings κ K t₀ α c) (z : Bounds κ k v w p H)
    (hL : ‖L‖ ≤ K) (hx : ‖X‖ = 1) (hy : ‖Y‖ = 1) :
    (cod v α w L X Y)^2 < (v^2/32)*(κ/(2*w^2)) := by
  have hw := z.wpos
  have hd : |⟪L X Y,X⟫-⟪L Y X,X⟫| ≤ 2 * K := by
    rw [two_mul]
    exact (abs_sub _ _).trans (add_le_add (tensor_unit hL hx hy hx) (tensor_unit hL hy hx hx))
  have hd' := pow_le_pow_left₀ (abs_nonneg _) hd 2
  rw [sq_abs] at hd'
  calc
    _ ≤ (v*α/w)^2 * (2*K)^2 := by
      rw [cod, mul_pow]; exact mul_le_mul_of_nonneg_left hd' (sq_nonneg _)
    _ = (2*K*α)^2 * (v^2/w^2) := by ring
    _ < (κ/64) * (v^2/w^2) := mul_lt_mul_of_pos_right g.mixed
      (div_pos z.vpos (sq_pos_of_pos hw))
    _ = _ := by ring

theorem shifted {R U M x y : ℝ} (z : Bounds κ k v w p H) (hk : 0 < κ)
    (hr : v^2/32 ≤ R-k^2) (hu : κ/(2*w^2) ≤ U-k^2)
    (hm : M^2 < (v^2/32)*(κ/(2*w^2))) (hxy : x^2+y^2 = 1) :
    k^2 < x^2*R + 2*x*y*M + y^2*U := by
  have hw := z.wpos
  have hl := lt_of_lt_of_le (div_pos z.vpos (by norm_num : (0:ℝ) < 32)) hr
  have hd := hm.trans_le (mul_le_mul hr hu (by positivity) hl.le)
  linarith only [Cap.determinant hl hd hxy,congrArg (fun z => k^2*z) hxy]

theorem Settings.oblique [Nontrivial E] (g : Settings κ K t₀ α c) (z : Bounds κ k v w p H)
    (hB : ‖B‖ ≤ K) (hD : ‖D‖ ≤ K) (hL : ‖L‖ ≤ K)
    (hx : ‖X‖ = 1) (hy : ‖Y‖ = 1) {Q a b : ℝ} (hQ : κ ≤ Q) (hab : a^2+b^2 = 1) :
    k^2 < a^2*⟪Rop v k p H α B D X,X⟫ + 2*a*b*cod v α w L X Y +
      b^2*Cap.tang Q w (v • Aop p α B) X Y :=
  shifted z g.lower (g.radial z hB hD hx) (g.tangent z hB hx hy hQ)
    (g.off_diagonal z hL hx hy) hab

#print axioms Settings.oblique
end Diameter.Band
