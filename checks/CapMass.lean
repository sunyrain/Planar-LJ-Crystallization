import CapPushSum
import CapAlign
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap
open scoped ContDiff Convolution

namespace Smooth

open Push Classical

variable {B : Bulk ℝ} {J : KernelData B} {X : Config ℝ} {M : Mesh} {g : Piece}

def twiceArea (t : Triple) := turn t.1 t.2.1 t.2.2

private theorem no_area (hb : B.correct) (hs : g.Shape) (hn : ¬g.Good) :
    |0 - B.b*g.turns| ≤ 200*g.cost := by
  have ht := Piece.turns_nonneg hs
  have hb₁ : B.b ≤ 1 := by nlinarith only [hb.2.1]
  rw [zero_sub,abs_neg,abs_of_nonneg (mul_nonneg hb.1.le ht)]
  refine (mul_le_of_le_one_left ht hb₁).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_left (show g.mass ≤ g.cost from
      le_add_of_nonneg_right (by positivity)) (by norm_num : (0:ℝ) ≤ 200)))
  cases g with
  | face a b c α β γ =>
    simp only [Piece.turns,Piece.tally,mul_one,add_zero,hs.2.2.2.2.2.1]
    linarith only [bad_mass hs hn]
  | side a b α β =>
    have he := Piece.side_mass (a:=a) (b:=b) hs.2.2.2
    simp only [Piece.turns,Piece.tally,mul_one,add_zero]
    unfold Dcost at he
    linarith only [he,toll_nonneg a b,hs.2.1.2,hs.2.2.1.2]
  | lone a α =>
    change 0 ≤ α at hs
    simp only [Piece.turns,Piece.mass,Piece.raw,Piece.tally,mul_one,Dcost]
    linarith only [hs]
  | hull a b c α =>
    change 1 ≤ α at hs
    simp only [Piece.turns,Piece.mass,Piece.raw,Piece.tally,mul_one,add_zero,toll_adjust,Dcost]
    linarith only [hs,toll_nonneg a b,toll_nonneg a c]

/-- The same local cost that controls the transport of corner charges
also controls the volume error, on every piece of the subdivision. -/
theorem area_cost (hb : B.correct) (hs : g.Shape) (hm : g.OnMesh X) :
    |(if g.Good then twiceArea g.triple else 0) - B.b*g.turns| ≤ 200*g.cost := by
  by_cases hh : g.Good
  · rw [if_pos hh]
    have he : (twiceArea g.triple-B.b)^2 ≤ 27/2*strain g.triple :=
      turn_excess_small hb (hh.isTriple hm)
    have hn := strain_nonneg g.triple
    have hp := Piece.mass_nonneg hs
    have ht : g.turns = 1 := by
      cases g with
      | face => simp [Piece.turns,Piece.tally,hs.2.2.2.2.2.1]
      | side | lone | hull => contradiction
    have hc : g.mass = 18*strain g.triple := by
      cases g with
      | face => exact good_mass hs hh
      | side | lone | hull => contradiction
    rw [Piece.cost,ht,Real.sqrt_one,one_mul,mul_one]
    have hu : |twiceArea g.triple-B.b| ≤ √g.mass := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by linarith only [hc,he,hn])
    linarith only [hp,hu,Real.sqrt_nonneg g.mass]
  rw [if_neg hh]
  exact no_area hb hs hh

theorem sum_area_cost (H : M.Valid X) (hn : X.Nodup) (hs : Loose X)
    (hp : M.Pointed X) (hb : B.correct) (hm : Margin J) :
    |(∑ t ∈ triples X, twiceArea t)-B.b*(2*(X.length:ℝ))| ≤
      200*(delta B X + √(2*(X.length:ℝ)*delta B X)) := by
  have hv := H.drawing hn hs
  rw [← H.good_sum hn hs hp,Drawing.goodSlots,Finset.sum_filter,
    ← Drawing.turns_total hv.counts,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_sum (fun i _ => area_cost hb (hv.shape i)
    (H.shapes (M.pieces.get_mem i)).2)).trans
  rw [← Finset.mul_sum]
  rw [Drawing.turns_total hv.counts]
  exact mul_le_mul_of_nonneg_left (Drawing.cost_total hv hb hm hn hs) (by norm_num)

end Smooth

end PlanarLJ.Cap
