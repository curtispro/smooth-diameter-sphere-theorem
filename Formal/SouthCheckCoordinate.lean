import Formal.QuotCheckMetric

/-! Change between coordinate and orthonormal moving-frame computations
of Levi-Civita curvature. The fields here are ordinary functions in a
normed chart and need not commute. -/
noncomputable section
open Filter Topology
open scoped ContDiff
set_option maxHeartbeats 1200000
namespace Diameter.SouthCheck.Coordinate
open QuotCheck
open SliceChart (Form)
variable {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
    (G : T → Form T) (F : T → T → T)
    (q U x y z : T)

/-- The index is the first argument to a vector field. -/
def N (U y : T) := fderiv ℝ (F y) q U + gamma G q U (F y q)
def conn (x y : T) := N G F q (F x q) y
def lie (x y : T) := fderiv ℝ (F y) q (F x q) - fderiv ℝ (F x) q (F y q)
def scalar (x y z : T) := G q (conn G F q x y) (F z q)
def bracket (x y z : T) := G q (lie F q x y) (F z q)
def iter (x y z : T) :=
  fderiv ℝ (fun p => conn G F p y z) q (F x q) + gamma G q (F x q) (conn G F q y z)

def Regular (F : T → T → T) (q : T) := ∀ x, ContDiffAt ℝ ∞ (F x) q

variable {G F q}

theorem metric_rule (h : MetricNear G q) {Y Z : T → T}
    (hy : DifferentiableAt ℝ Y q) (hz : DifferentiableAt ℝ Z q) (U : T) :
    fderiv ℝ (fun p => G p (Y p) (Z p)) q U =
      G q (fderiv ℝ Y q U + gamma G q U (Y q)) (Z q) +
      G q (Y q) (fderiv ℝ Z q U + gamma G q U (Z q)) := by
  have hg := (h.self_of_nhds.smooth.differentiableAt (by simp)).hasFDerivAt
  rw [((hg.clm_apply hy.hasFDerivAt).clm_apply hz.hasFDerivAt).fderiv]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply,h.compat,map_add]
  ring

theorem skew (h : MetricNear G q) (hr : Regular F q)
    (hc : ∀ y z, ∀ᶠ p in 𝓝 q, G p (F y p) (F z p) = G q (F y q) (F z q))
    (x y z : T) : scalar G F q x y z + scalar G F q x z y = 0 := by
  have he : (fun p => G p (F y p) (F z p)) =ᶠ[𝓝 q] (fun _ => G q (F y q) (F z q)) := hc y z
  have hm := metric_rule h ((hr y).differentiableAt (by simp))
    ((hr z).differentiableAt (by simp)) (F x q)
  rw [he.fderiv_eq,fderiv_const_apply,ContinuousLinearMap.zero_apply] at hm
  unfold scalar conn N
  rw [h.self_of_nhds.symm _ (F y q)]
  exact hm.symm

omit [FiniteDimensional ℝ T] in
theorem torsion (h : MetricNear G q) (F : T → T → T) (x y : T) :
    lie F q x y = conn G F q x y - conn G F q y x := by
  simp only [conn,N,lie,h.torsion (F y q) (F x q),add_sub_add_right_eq_sub]

theorem koszul (h : MetricNear G q) (hr : Regular F q)
    (hc : ∀ y z, ∀ᶠ p in 𝓝 q, G p (F y p) (F z p) = G q (F y q) (F z q))
    (x y z : T) :
    scalar G F q x y z =
      (bracket G F q x y z - bracket G F q y z x + bracket G F q z x y)/2 := by
  have hh (a b c : T) :
      bracket G F q a b c = scalar G F q a b c - scalar G F q b a c := by
    simp only [bracket,torsion h,scalar,map_sub,ContinuousLinearMap.sub_apply]
  simp only [hh]
  linarith only [skew h hr hc x y z,skew h hr hc y z x,skew h hr hc z x y]

theorem conn_diff (h : MetricNear G q) (hr : Regular F q) (x y : T) :
    DifferentiableAt ℝ (fun p => conn G F p x y) q := by
  have hx := (hr x).differentiableAt (by simp)
  have hy := (hr y).differentiableAt (by simp)
  have hd := ((hr y).fderiv_right (m:=∞) (by simp)).differentiableAt (by simp)
  have hg := h.self_of_nhds.gamma_smooth.differentiableAt (by simp)
  exact (hd.clm_apply hx).add ((hg.clm_apply hx).clm_apply hy)

theorem conn_deriv (h : MetricNear G q) (hr : Regular F q) (U x y : T) :
    fderiv ℝ (fun p => conn G F p x y) q U =
      N G F q (fderiv ℝ (F x) q U) y + fderiv ℝ (fderiv ℝ (F y)) q U (F x q) +
      fderiv ℝ (gamma G) q U (F x q) (F y q) +
      gamma G q (F x q) (fderiv ℝ (F y) q U) := by
  have hx := ((hr x).differentiableAt (by simp)).hasFDerivAt
  have hy := ((hr y).differentiableAt (by simp)).hasFDerivAt
  have hd := (((hr y).fderiv_right (m:=∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have hg := (h.self_of_nhds.gamma_smooth.differentiableAt (by simp)).hasFDerivAt
  unfold conn N
  rw [((hd.clm_apply hx).fun_add ((hg.clm_apply hx).clm_apply hy)).fderiv]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply]
  abel

theorem commutator (h : MetricNear G q) (hr : Regular F q) (x y z : T) :
    QuotCheck.curvature (gamma G) q (F x q) (F y q) (F z q) =
      iter G F q x y z - iter G F q y x z - N G F q (lie F q x y) z := by
  have hs := ((hr z).isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))).eq (F x q) (F y q)
  simp only [iter,conn_deriv h hr,hs]
  simp only [QuotCheck.curvature,conn,N,lie,map_add,
    map_sub,ContinuousLinearMap.sub_apply]
  abel

theorem first_iter (h : MetricNear G q) (hr : Regular F q) (a x y z : T) :
    G q (iter G F q a x y) (F z q) =
    fderiv ℝ (fun p => scalar G F p x y z) q (F a q) -
    G q (conn G F q x y) (conn G F q a z) := by
  unfold scalar
  rw [metric_rule h (conn_diff h hr _ _) ((hr z).differentiableAt (by simp))]
  rw [iter]
  simp only [conn,N,add_sub_cancel_right]

theorem riemann (h : MetricNear G q) (hr : Regular F q) (x y z w : T) :
    G q (QuotCheck.curvature (gamma G) q (F x q) (F y q) (F z q)) (F w q) =
    fderiv ℝ (fun p => scalar G F p y z w) q (F x q) -
    G q (conn G F q y z) (conn G F q x w) -
    (fderiv ℝ (fun p => scalar G F p x z w) q (F y q) -
    G q (conn G F q x z) (conn G F q y w)) -
    G q (N G F q (lie F q x y) z) (F w q) := by
  simp only [commutator h hr,map_sub,ContinuousLinearMap.sub_apply,first_iter h hr]

#print axioms riemann
#print axioms koszul
end Diameter.SouthCheck.Coordinate
