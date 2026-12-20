import RecPanel
import RecCount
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

theorem seam_nonneg {ν : Pt} (p : Piece B ν) : 0 ≤ seam p := by
  unfold seam patchLoss
  positivity

def loss (A : D.Placement T) (I : Finset (Slot P)) (S : Finset Pt) (y : Pt) :=
  -(vsum (A.keep I S).toList (pair B y))/2

theorem repair (hb : B.correct) (hs : Stock B P T S) (I : Finset (Slot P)) :
    (∑ y ∈ S \ A.allSites I S, A.loss I S y) ≤
      ∑ i ∈ I, 4*seam (D.p i.1) := by
  let W := S \ A.allSites I S
  let w := fun i : Slot P => 5000/((D.p i.1).m:ℝ)^4
  have hw (i) : 0 ≤ w i := by unfold w; positivity
  have hgrid : onGrid B W := fun x hx => ((hs _).mp (Finset.mem_sdiff.mp hx).1).1
  have he : onGrid B (A.keep I S) := fun x hx => ((hs _).mp (A.kept.mp hx).1).1
  have bound (y) (hy : y ∈ W) : ∃ i ∈ I, A.box i y ∧ A.loss I S y ≤ w i := by
    obtain ⟨h,ho⟩ := Finset.mem_sdiff.mp hy
    obtain ⟨i,hi,hb'⟩ := A.covered (I := I) h (fun hh => ho (Finset.mem_union_left _ hh))
    refine ⟨i,hi,hb',?_⟩
    have hm : 0 < (D.p i.1).m := by
      exact_mod_cast (show (0:ℝ) < (D.p i.1).m by linarith [(D.p i.1).size.mlo])
    have ht := remote_row (x := y) hb hm (sep_grid hb he)
      (fun x hx => A.depth hs h ho hi hb' (Finset.mem_toList.mp hx))
    unfold loss w
    simp only [div_eq_mul_inv] at ht ⊢
    linarith only [ht]
  apply (charge_cover A.box w (fun i _ => hw i) bound).trans
  apply Finset.sum_le_sum
  intro i _
  have h := mul_le_mul_of_nonneg_right (A.box_count hb hgrid i) (hw i)
  unfold seam patchLoss
  unfold w at h ⊢
  simp only [div_eq_mul_inv] at h ⊢
  linarith only [h,sq_nonneg (((D.p i.1).m:ℝ)+2)]

theorem kept_rows (hb : B.correct) (hs : Stock B P T S) (I : Finset (Slot P)) :
    (∑ x ∈ A.keep I S, rowDelta B (A.allSites I S).toList x) ≤
    (∑ x ∈ A.keep I S, rowDelta B S.toList x) + ∑ i ∈ I, 4*seam (D.p i.1) := by
  let W := S \ A.allSites I S
  let E := S ∩ A.allSites I S
  have h (x) (hx : x ∈ A.keep I S) :
      rowDelta B (A.allSites I S).toList x ≤ rowDelta B S.toList x +
      ∑ y ∈ W, -(pair B y x)/2 := by
    have hn := nonposSubset (A.allSites I S).toList E.toList (pair B x)
      (Finset.nodup_toList _) (fun _ hy =>
        Finset.mem_toList.mpr (Finset.mem_inter.mp (Finset.mem_toList.mp hy)).2)
      (fun _ hy => A.keep_attract hb hs hx (Finset.mem_toList.mp hy))
    have eq : ∑ y ∈ W, -(pair B y x)/2 = -(∑ y ∈ W, pair B x y)/2 := by
      rw [← Finset.sum_neg_distrib,Finset.sum_div]
      exact Finset.sum_congr rfl (by intro y _; rw [pairSymm B y x])
    have es := Finset.sum_sdiff (f := pair B x) (show E ⊆ S from Finset.inter_subset_left)
    rw [show S \ E = W by ext z; simp [E,W]] at es
    rw [eq,rowDelta,rowDelta,vsum_toList,vsum_toList]
    rw [vsum_toList,vsum_toList] at hn
    linarith only [es,hn]
  have hh := Finset.sum_le_sum h
  rw [Finset.sum_add_distrib,Finset.sum_comm (s := A.keep I S) (t := W)] at hh
  apply hh.trans
  apply add_le_add le_rfl
  apply le_trans _ (A.repair hb hs I)
  apply Finset.sum_le_sum
  intro y _
  rw [loss,vsum_toList,← Finset.sum_div,Finset.sum_neg_distrib]

theorem total (hb : B.correct) (hs : Stock B P T S) (hI : A.Exact I) :
    delta B (A.allSites I S).toList ≤
    (∑ x ∈ A.keep I S, rowDelta B S.toList x) +
      ∑ i ∈ I, (cellPartial B i.1.val (D.p i.1).l (D.p i.1).X (D.p i.1).k +
        14*seam (D.p i.1)) := by
  let f := rowDelta B (A.allSites I S).toList
  have hd : Disjoint (A.keep I S) (I.biUnion A.atoms) := by
    rw [Finset.disjoint_left]
    intro x hx h
    obtain ⟨i,hi,hi'⟩ := Finset.mem_biUnion.mp h
    exact (A.kept.mp hx).2 _ hi (A.atom_box hi')
  have hp : (↑I : Set (Slot P)).PairwiseDisjoint A.atoms := by
    intro i hi j _ hn
    rw [Function.onFun,Finset.disjoint_left]
    exact fun x h k => hn (A.unique_box ((hI i).mp hi)
      (A.inside (A.atom_box h)) (A.inside (A.atom_box k)))
  have eq : delta B (A.allSites I S).toList = ∑ x ∈ A.allSites I S, f x := by
    rw [delta,natR_real,← rowDelta_sum,vsum_toList]
  rw [eq,allSites,Finset.sum_union hd,Finset.sum_biUnion hp]
  apply (add_le_add (A.kept_rows hb hs I)
    (Finset.sum_le_sum (s := I) (fun i hi => A.panel_sum hb hs hI hi))).trans
  rw [add_assoc,← Finset.sum_add_distrib]
  apply add_le_add le_rfl
  apply Finset.sum_le_sum
  intro i _
  dsimp only
  linarith

end Layout.Placement
end PlanarLJ.Recovery
