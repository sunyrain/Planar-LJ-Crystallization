import CapPushCurrent
import CapPushGood
import CapPush
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Push

open scoped ComplexConjugate

def Mesh.vectorModel (M : Mesh) (Z : Layer) (F : Pt → ℂ) :=
  Z.ε * (∑ i, ((M.draw Z.X).part i).model Z F).re

def Mesh.Well (M : ℕ → Mesh) (Y : ℕ → Layer) : Prop :=
  ∀ᶠ j in atTop, (M j).Valid (Y j).X

variable {B : Bulk ℝ} {J : KernelData B} {h : ℕ → ℕ} {e : ℝ}
  {Y : ℕ → Layer} {R : ℕ → Mesh} {M : Mesh} {Z : Layer} {F : Pt → ℂ} {L : ℝ}

theorem testPair_re (u v : ℂ) : testPair u v = (conj u*v).re := by
  rw [testPair,Complex.mul_re,Complex.conj_re,Complex.conj_im,neg_mul,sub_neg_eq_add]

theorem Mesh.Valid.pairing_eq (H : M.Valid Z.X) (hs : Loose Z.X) (F : Pt → ℂ) :
    (M.draw Z.X).pairing Z F = Z.ε * (∑ i, ((M.draw Z.X).part i).shifted Z F).re := by
  simp only [Drawing.pairing,Piece.shifted,Finset.sum_sub_distrib,
    H.closed (weighted_cut hs F) (weighted_odd Z F),sub_zero,Complex.re_sum,testPair_re]
  rfl

theorem Mesh.Valid.pairing_bound (H : M.Valid Z.X) (hs : Loose Z.X)
    (hb : B.correct) (hm : Margin J) (hf : Lip F L) :
    |(M.draw Z.X).pairing Z F-M.vectorModel Z F| ≤
      5000*L*Z.ε^2*(delta B Z.X+√(2*(Z.X.length:ℝ)*delta B Z.X)) := by
  have hv := H.drawing Z.sep.1 hs
  rw [H.pairing_eq hs,Mesh.vectorModel,← mul_sub,← Complex.sub_re,← Finset.sum_sub_distrib,
    abs_mul,abs_of_pos Z.pos]
  rw [show 5000*L*Z.ε^2 = Z.ε*(5000*L*Z.ε) by ring,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ Z.pos.le
  apply ((Complex.abs_re_le_norm _).trans (norm_sum_le _ _)).trans
  apply (Finset.sum_le_sum fun i _ => Piece.close_model hf hs (hv.shape i)
    (H.shapes (M.pieces.get_mem i)).2).trans
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (Drawing.cost_total hv hb hm Z.sep.1 hs)
    (mul_nonneg (mul_nonneg (by norm_num) hf.1) Z.pos.le)

theorem Mesh.Well.ready (H : Mesh.Well R Y) (hy : Confined B h Y e) :
    Ready (fun j => (R j).draw (Y j).X) Y := by
  filter_upwards [H,hy.control] with j hj hc
  exact hj.drawing (Y j).sep.1 hc.2.1

/-- The mesh-to-model error has no area or multiplicity hypothesis. -/
theorem Mesh.Well.vector_vanish (H : Mesh.Well R Y) (hy : Confined B h Y e)
    (hb : B.correct) (hm : Margin J) (hf : Lip F L) :
    Tendsto (fun j => ((R j).draw (Y j).X).pairing (Y j) F -
      (R j).vectorModel (Y j) F) atTop (𝓝 0) := by
  have hr := H.ready hy
  have ht := hr.excess_vanish hy hb hm
  have hu := (ht.add (moment_vanish hy (hr.excess_nonneg hy hb hm) ht)).const_mul (5000*L)
  rw [add_zero,mul_zero] at hu
  apply Metric.tendsto_nhds.mpr
  intro δ hd
  filter_upwards [H,hy.control,hu.eventually_lt_const hd] with j hj hc he
  rw [Real.dist_eq,sub_zero]
  exact (hj.pairing_bound hc.2.1 hb hm hf).trans_lt (by convert he using 1; ring)

end PlanarLJ.Cap.Push
