import CapPushDraw
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Push

def xy (z : ℂ) : Pt := (z.re,z.im)

theorem norm_xy (z : ℂ) : norm2 (xy z) = ‖z‖^2 := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  rfl

def testPair (u v : ℂ) : ℝ := u.re*v.re+u.im*v.im

theorem pair_le (u v : ℂ) : |testPair u v| ≤ ‖u‖*‖v‖ := by
  apply abs_le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,← Complex.normSq_eq_norm_sq,← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply,Complex.normSq_apply,testPair]
  linarith only [sq_nonneg (u.re*v.im-u.im*v.re)]

def weightTest (χ : Cut) (F : Pt → ℂ) (z : Pt) := ((χ.f z:ℂ)^2)*F z

namespace Drawing
open Classical

variable {Z : Layer} {R : Drawing}

def slots (R : Drawing) (a : Pt) :=
  Finset.univ.filter fun i => a = (R.part i).rep

def siteMass (R : Drawing) (Z : Layer) (a : Pt) :=
  Z.ε * ∑ i ∈ R.slots a, (R.part i).mass

def siteCurrent (R : Drawing) (Z : Layer) (a : Pt) :=
  xy ((Z.ε:ℂ) * ∑ i ∈ R.slots a, (R.part i).current R.edge)

def pairing (R : Drawing) (Z : Layer) (F : Pt → ℂ) :=
  Z.ε * ∑ i, testPair (F (Z.point (R.part i).rep)) ((R.part i).current R.edge)

theorem site_price (H : R.Valid Z.X) (a : Pt) :
    0 ≤ R.siteMass Z a ∧ norm2 (R.siteCurrent Z a) ≤ (52/9 * R.siteMass Z a)^2 := by
  have hp (i) := Piece.mass_nonneg (H.shape i)
  have hu := (norm_sum_le (R.slots a) _).trans (Finset.sum_le_sum
    (fun i _ => Piece.current_le (H.shape i) (H.price i)))
  rw [← Finset.mul_sum] at hu
  refine ⟨mul_nonneg Z.pos.le (Finset.sum_nonneg (fun i _ => hp i)),?_⟩
  rw [siteCurrent,norm_xy,siteMass,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Z.pos]
  apply pow_le_pow_left₀ (mul_nonneg Z.pos.le (norm_nonneg _))
  exact (mul_le_mul_of_nonneg_left hu Z.pos.le).trans_eq (by ring)

private theorem vsum_list {X : Config ℝ} (hn : X.Nodup) (f : Pt → ℝ) :
    vsum X f = ∑ x ∈ X.toFinset, f x := by
  rw [List.sum_toFinset _ hn]
  clear hn
  induction X with
  | nil => rfl
  | cons a L ih => simp only [List.map_cons,List.sum_cons,← ih]; rfl

private theorem collect (H : R.Valid Z.X) (f : Pt → Fin R.n → ℝ) :
    vsum Z.X (fun x => ∑ i ∈ R.slots x, f x i) =
      ∑ i, f (R.part i).rep i := by
  rw [vsum_list Z.sep.1]
  simp only [slots,Finset.sum_filter]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Finset.sum_ite_eq',if_pos (List.mem_toFinset.mpr (H.site i))]

theorem mass_eq (H : R.Valid Z.X) (χ : Cut) :
    act Z χ (R.siteMass Z) = Z.ε * ∑ i, test Z χ (R.part i).rep * (R.part i).mass := by
  rw [← collect H (fun a i => test Z χ a * (R.part i).mass),← sum_mul,act]
  apply vsumCongr
  intro x _
  rw [siteMass,← Finset.mul_sum,test]
  ring

theorem current_eq (H : R.Valid Z.X) (χ : Cut) (F : Pt → ℂ) :
    act Z χ (fun x => dot (xy (F (Z.point x))) (R.siteCurrent Z x)) =
      R.pairing Z (weightTest χ F) := by
  rw [pairing,← collect H (fun a i => testPair (weightTest χ F (Z.point a))
    ((R.part i).current R.edge)),← sum_mul,act]
  apply vsumCongr
  intro x _
  simp only [siteCurrent,xy,dot,weightTest,← Complex.ofReal_pow,Complex.re_ofReal_mul,
    Complex.im_ofReal_mul,Complex.re_sum,Complex.im_sum,testPair,Finset.sum_add_distrib,
    ← Finset.mul_sum]
  ring

/-- Uniform total variation before taking limits. -/
theorem pairing_bound {B : Bulk ℝ} {J : KernelData B}
    (H : R.Valid Z.X) (hb : B.correct) (hm : Margin J) (hs : Loose Z.X)
    {F : Pt → ℂ} {C : ℝ} (hc : 0 ≤ C) (hf : ∀ x ∈ Z.X, ‖F (Z.point x)‖ ≤ C) :
    |R.pairing Z F| ≤ C*(52/9)*(Z.ε*delta B Z.X) := by
  rw [pairing,abs_mul,abs_of_pos Z.pos]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    (pair_le _ _).trans (mul_le_mul (hf _ (H.site i)) (Piece.current_le (H.shape i)
      (H.price i)) (norm_nonneg _) hc))
  rw [← Finset.mul_sum,← Finset.mul_sum] at h
  have hl := (Finset.abs_sum_le_sum_abs _ _).trans h
  have hu := mul_le_mul_of_nonneg_left (total_le H hb hm Z.sep.1 hs)
    (by norm_num : (0:ℝ) ≤ 52/9)
  exact (mul_le_mul_of_nonneg_left (hl.trans (mul_le_mul_of_nonneg_left hu hc))
    Z.pos.le).trans_eq (by ring)

end Drawing
end PlanarLJ.Cap.Push
