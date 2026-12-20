import RecShallow
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Recovery
open Classical
variable {B : Bulk ℝ} {P : Poly} {T : ℝ}

variable {J : ℕ} {ε : ℝ} {D : Layout B P J ε}
namespace Layout.Placement
variable (A : D.Placement T) {i j : Slot P} {x y : Pt}

variable {S : Finset Pt} {I : Finset (Slot P)}

private theorem shallow_rows (hb : B.correct) (hs : Stock B P T S) (hI : A.Exact I)
    (ht : 6*D.L < T*P.r) {W : Finset Pt}
    (hw : ∀ x ∈ W, x ∈ A.keep I S ∧ ¬ inner P T J x) :
    (∑ x ∈ W, rowDelta B S.toList x) ≤ 1536*cornersCost P (6*D.L) +
      ∑ i ∈ I, 2000*seam (D.p i.1) := by
  have hg : onGrid B W := fun x hx => ((hs x).mp (A.kept.mp (hw _ hx).1).1).1
  have h (x) (hx : x ∈ W) : rowDelta B S.toList x ≤ 1536 :=
    stock_crude hb hs (A.kept.mp (hw _ hx).1).1
  let U := junction P T D.L
  have h₁ : ((W.filter U).card:ℝ) ≤ cornersCost P (6*D.L) :=
    corners_total hb (fun x hx => hg _ (Finset.mem_filter.mp hx).1) (by linarith [D.long]) ht
      (fun _ hx => (Finset.mem_filter.mp hx).2)
  let V := W.filter (fun x => ¬ U x)
  have h₂ : (V.card:ℝ) ≤ ∑ i ∈ I, 10368*((D.p i.1).m:ℝ)^2 := by
    apply (cover_card (I := I) A.endStrip (by
      intro x hx
      obtain ⟨hx,hc⟩ := Finset.mem_filter.mp hx
      exact A.shallow_cover hs hI (hw x hx).1 (hw x hx).2 hc)).trans
    exact Finset.sum_le_sum (fun i _ =>
      A.ends_count hb (fun x hx => hg _ (Finset.mem_filter.mp hx).1) i)
  have he : ((W.filter U).card:ℝ) + V.card = W.card := by
    simpa [V] using Finset.sum_filter_add_sum_filter_not W U (fun _ => (1:ℝ))
  have hx : 1536 * (∑ i ∈ I, 10368*((D.p i.1).m:ℝ)^2) ≤
      ∑ i ∈ I, 2000*seam (D.p i.1) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    unfold seam patchLoss
    linarith only [sq_nonneg ((D.p i.1).m:ℝ),Nat.cast_nonneg (α := ℝ) (D.p i.1).m,
      show (0:ℝ) ≤ (D.p i.1).l^2/((D.p i.1).m:ℝ)^4 by positivity]
  apply (Finset.sum_le_sum h).trans
  rw [Finset.sum_const,nsmul_eq_mul]
  linarith only [hx,he,h₁,h₂]

theorem cost (hb : B.correct) (hs : Stock B P T S) (hI : A.Exact I)
    (ht : 1 < T) (hL : 6*D.L < T*P.r) (he : 0 < ε) :
    delta B (A.allSites I S).toList ≤
      (1+ε)*(2*area P.g*T) + (3072*shellCost P/((J:ℝ)+1))*T +
      1536*cornersCost P (6*D.L) := by
  have hpay :
      (∑ i ∈ I, 2000*seam (D.p i.1)) +
      (∑ i ∈ I, (cellPartial B i.1.val (D.p i.1).l (D.p i.1).X (D.p i.1).k +
        14*seam (D.p i.1))) ≤ (1+ε)*(2*area P.g*T) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (A.budget ht I (fun i h => (hI i).mp h))
      (by positivity : 0 ≤ 1+ε))
    rw [← Finset.sum_add_distrib,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have h := D.price i.1
    unfold Piece.bill at h
    have hp := seam_nonneg (D.p i.1)
    unfold seam at hp ⊢
    linarith only [h,hp]
  have hdeep := inner_sum hb hs ht.le J (Y := (A.keep I S).filter (inner P T J)) (by
    intro x hx
    obtain ⟨h,h'⟩ := Finset.mem_filter.mp hx
    exact ⟨(A.kept.mp h).1,h'⟩)
  have hsh := A.shallow_rows hb hs hI hL (W := (A.keep I S).filter (fun x => ¬ inner P T J x))
    (fun _ hx => Finset.mem_filter.mp hx)
  have htot := A.total hb hs hI
  rw [← Finset.sum_filter_add_sum_filter_not (A.keep I S) (inner P T J)] at htot
  linarith only [hdeep,hsh,htot,hpay]

end Layout.Placement
end PlanarLJ.Recovery
