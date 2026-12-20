import RecCount
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Recovery
open Classical
variable {B : Bulk ℝ} {P : Poly} {T : ℝ}

open Layout.Placement
variable {S Y : Finset Pt}

def inner (P : Poly) (T : ℝ) (j : ℕ) (x : Pt) :=
  ∀ ν ∈ P.F, dot x ν ≤ T*P.c ν - 2*j

theorem stock_row (hb : B.correct) (hs : Stock B P T S) {j : ℕ} {x : Pt}
    (hx : x ∈ S) (h : inner P T j x) :
    rowDelta B S.toList x ≤ 3072 / (((j:ℝ)+1)*(j+2)) := by
  have hl := ((hs _).mp hx).1
  have hc : ∀ y ∈ (latticeBox B.b j).map (plusP x), y ∈ S.toList := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
    refine Finset.mem_toList.mpr ((hs _).mpr
      ⟨latticePlus hl (boxLattice _ _ _ hz),?_⟩)
    intro ν hn
    have he := projections (frame (P.normal _ hn)) (by positivity : (0:ℝ) ≤ 2*j)
      (x := x) (y := plusP x z) (by
        rw [plusDist]; simpa only [natR_real] using boxRadius hb.2.1 hz)
    linarith only [h ν hn,he.1.1]
  have hr := nonposSubset _ _ (pair B x) (plusNodup _ (latticeNodup hb.1 j)) hc
    (fun y hy => latticeAttract hb hl ((hs _).mp (Finset.mem_toList.mp hy)).1)
  rw [translatedRow] at hr
  have he := rowError hb j
  simp only [err,natR_real,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,div_eq_mul_inv] at he
  unfold rowDelta
  simp only [div_eq_mul_inv]
  linarith only [hr,he]

theorem stock_crude (hb : B.correct) (hs : Stock B P T S) {x : Pt} (hx : x ∈ S) :
    rowDelta B S.toList x ≤ 1536 := by
  have h := stock_row hb hs hx (j := 0) (by intro ν hn; simpa using ((hs _).mp hx).2 ν hn)
  norm_num at h
  exact h

def shellCost (P : Poly) := (P.F.card:ℝ) * (72*P.R)

private theorem band (hb : B.correct) (hs : Stock B P T S) (ht : 1 ≤ T) (j : ℕ)
    (h : ∀ x ∈ Y, x ∈ S ∧ inner P T j x ∧ ¬inner P T (j+1) x) :
    (Y.card:ℝ) ≤ shellCost P*T := by
  let E := fun ν x => strip (fun y => dot y ν) (cross ν) (2*(P.R*T))
    (2*(T*P.c ν-2*((j:ℝ)+1))) x
  have h1 : 1 ≤ P.R*T := one_le_mul_of_one_le_of_one_le P.hR ht
  obtain ⟨m,hm,hl,hu⟩ := nearNat realField (show 1 ≤ 2*(P.R*T) by linarith)
  apply (cover_card (I := P.F) E (by
    intro x hx
    obtain ⟨hxs,hj,hj'⟩ := h x hx
    unfold inner at hj'
    push_neg at hj'
    obtain ⟨ν,hn,hn'⟩ := hj'
    have hy := abs_le.mp (dilate_proj (by linarith : 0 < T)
      ((hs _).mp hxs).2 (P.normal _ hn)).2
    push_cast at hn'
    refine ⟨ν,hn,?_,?_,?_,?_⟩ <;> linarith only [hn',hj ν hn,hy])).trans
  have ha (ν) (hn : ν ∈ P.F) : ((Y.filter (E ν)).card:ℝ) ≤ 72*(P.R*T) := by
    have hg : onGrid B (Y.filter (E ν)) := fun x hx =>
      ((hs x).mp (h x (Finset.mem_filter.mp hx).1).1).1
    have hh := stripCap (frame (P.normal _ hn)) hm hl (2*(T*P.c ν-2*((j:ℝ)+1)))
      _ (sep_grid hb hg) (fun x hx => (Finset.mem_filter.mp (Finset.mem_toList.mp hx)).2)
    rw [Finset.length_toList] at hh
    rw [natR_real] at hu
    linarith only [hu,show ((Y.filter (E ν)).card:ℝ) ≤ 6*(3*m) by exact_mod_cast hh]
  apply (Finset.sum_le_sum ha).trans
  rw [Finset.sum_const,nsmul_eq_mul,shellCost]
  exact le_of_eq (by ring)

theorem inner_sum (hb : B.correct) (hs : Stock B P T S) (ht : 1 ≤ T) (J : ℕ)
    (h : ∀ x ∈ Y, x ∈ S ∧ inner P T J x) :
    (∑ x ∈ Y, rowDelta B S.toList x) ≤ (3072*shellCost P/((J:ℝ)+1))*T := by
  have aux (k j : ℕ) (hk : (P.R+2)*T ≤ (j:ℝ)+k) (Z : Finset Pt)
      (hz : ∀ x ∈ Z, x ∈ S ∧ inner P T j x) :
      (∑ x ∈ Z, rowDelta B S.toList x) ≤ (3072*shellCost P/((j:ℝ)+1))*T := by
    induction k generalizing j Z with
    | zero =>
      obtain ⟨ν,hn⟩ := poly_nonempty P
      have he : Z = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro x hx
        have hr := (abs_le.mp (dilate_proj (by linarith : 0 < T)
          ((hs _).mp (hz x hx).1).2 (P.normal _ hn)).1).1
        norm_num at hk
        linarith only [hk,hr,(hz x hx).2 ν hn,ht,one_le_mul_of_one_le_of_one_le P.hR ht,
          mul_le_mul_of_nonneg_left (P.price _ hn).2 (show 0 ≤ T by linarith)]
      rw [he,Finset.sum_empty]
      unfold shellCost
      have := P.hR
      positivity
    | succ k ih =>
      let R := Z.filter (inner P T (j+1))
      let W := Z.filter (fun x => ¬ inner P T (j+1) x)
      have hr := ih (j+1) (by push_cast at hk ⊢; linarith) R (fun x hx =>
        ⟨(hz x (Finset.mem_filter.mp hx).1).1,(Finset.mem_filter.mp hx).2⟩)
      have hw := band hb hs ht j (Y := W) (by
        intro x hx
        obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hx
        exact ⟨(hz x h₁).1,(hz x h₁).2,h₂⟩)
      have hsum := Finset.sum_le_sum (s := W) (fun x hx =>
        stock_row hb hs (hz x (Finset.mem_filter.mp hx).1).1 (hz x (Finset.mem_filter.mp hx).1).2)
      rw [Finset.sum_const,nsmul_eq_mul] at hsum
      have hh := hsum.trans (mul_le_mul_of_nonneg_right hw (by positivity))
      rw [← Finset.sum_filter_add_sum_filter_not Z (inner P T (j+1))]
      apply (add_le_add hr hh).trans
      push_cast
      apply le_of_eq
      field_simp
      ring
  obtain ⟨k,hk⟩ := exists_nat_gt ((P.R+2)*T)
  exact aux k J (by linarith [Nat.cast_nonneg (α := ℝ) J]) Y h
end PlanarLJ.Recovery
