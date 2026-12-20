import RecAssembly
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

private theorem fill (hs : Stock B P T S) (hI : A.Exact I) (hi : i ∈ I)
    (hx : x ∈ (D.p i.1).X)
    (hc : ¬corner i.1.val (D.p i.1).l ((D.p i.1).m+5) x)
    (hy : y ∈ extSites B i.1.val (D.p i.1).l (D.p i.1).k)
    (hd : d2 x y ≤ ((D.p i.1).m:ℝ)*(D.p i.1).m) :
    plusP (A.z i) y ∈ A.allSites I S := by
  obtain ⟨hl,hn,ho⟩ := mem_extSites.mp hy
  have hwide := A.near_box (A.local_box.mpr ((D.p i.1).ok.2.1 x hx))
    (y := plusP (A.z i) y) (by rw [shifted]; exact hd)
  have hlegal := (hI i).mp hi
  apply Finset.mem_union_left
  apply A.kept.mpr
  refine ⟨(hs _).mpr ⟨latticePlus (A.lattice _) (boxLattice _ _ _ hl),?_⟩,?_⟩
  · intro w hw
    by_cases h : w = i.1.val
    · subst w
      rw [show dot (plusP (A.z i) y) i.1.val = dot (A.z i) i.1.val + dot y i.1.val by
        unfold dot plusP; ring]
      by_contra! h
      obtain ⟨h₁,h₂⟩ := projections (frame (P.normal _ i.1.property)) (by positivity) hd
      have hm := (D.p i.1).size.long
      apply hc
      refine ⟨⟨by linarith [A.normal i],by linarith⟩,?_⟩
      by_contra! h'
      apply ho
      unfold inSquare inInterval
      refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> linarith only [hm,h,h',h₂,hn,A.normal i,(D.p i.1).size.mlo]
    linarith only [A.clear hlegal hwide hw h,D.long]
  intro j _ h
  obtain rfl := A.unique_box hlegal hwide (A.inside h)
  exact ho (A.local_box.mp h)

private theorem trim (hb : B.correct) (hs : Stock B P T S) (hI : A.Exact I) (hi : i ∈ I)
    (hx : x ∈ (D.p i.1).X) {Y : Config ℝ} (hn : Y.Nodup)
    (ha : ∀ y ∈ (D.p i.1).X, y ∈ Y)
    (hin : ∀ y ∈ Y, plusP (A.z i) y ∈ A.allSites I S) :
    vsum (A.allSites I S).toList (pair B (plusP (A.z i) x)) ≤ vsum Y (pair B x) := by
  have he : vsum (Y.map (plusP (A.z i))) (pair B (plusP (A.z i) x)) = vsum Y (pair B x) := by
    rw [sumMap]
    apply vsumCongr
    intro y _
    simp only [pair,shifted,show plusP (A.z i) x = plusP (A.z i) y ↔ x = y from
      ⟨plusInj _,congrArg _⟩]
  rw [← he]
  apply trim_negative (Finset.nodup_toList _) (plusNodup _ hn)
  · intro y hy
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
    exact Finset.mem_toList.mpr (hin z hz)
  intro y hy ho
  apply A.outside_attract hb hs hI hi hx (Finset.mem_toList.mp hy)
  intro hy'
  obtain ⟨z,hz,rfl⟩ := A.atom.mp hy'
  exact ho (List.mem_map.mpr ⟨z,ha z hz,rfl⟩)

theorem panel_row (hb : B.correct) (hs : Stock B P T S) (hI : A.Exact I)
    (hi : i ∈ I) (hx : x ∈ (D.p i.1).X) :
    let p := D.p i.1
    rowDelta B (A.allSites I S).toList (plusP (A.z i) x) ≤
      cellRow B i.1.val p.l p.X p.k x + 5000/(p.m:ℝ)^4 +
        fixedCut (corner i.1.val p.l ((p.m:ℝ)+5) x) := by
  let p := D.p i.1
  dsimp only
  unfold rowDelta cellRow fixedCut
  split
  · have hh := A.trim hb hs hI hi hx p.ok.1 (fun _ h => h) (fun _ h => A.placed hi h)
    linarith only [hh,outsideLower hb i.1.val p.l x p.k,alphaTwo hb,
      show (0:ℝ) ≤ 5000/(p.m:ℝ)^4 by positivity]
  rename_i hc
  obtain ⟨Y,Z,he,hy,hz⟩ := PlanarLJ.Analysis.partition (extSites B i.1.val p.l p.k)
    (fun z => d2 x z ≤ (p.m:ℝ)*p.m)
  obtain ⟨sy,sz,hY,_⟩ := sepPart (ext_sep hb _ _ _) he
  have hn := ext_append p.ok p.ok.1 sy.1 (fun _ h => h) hY
  have hh := A.trim hb hs hI hi hx hn (fun _ h => List.mem_append.mpr (Or.inl h)) (by
    intro z hz'
    rcases List.mem_append.mp hz' with h|h
    · exact A.placed hi h
    exact A.fill hs hI hi hx hc (hY _ h) (hy _ h))
  have hm : 0 < p.m := by exact_mod_cast (show (0:ℝ) < p.m by linarith [p.size.mlo])
  have ht := remote_row (x:=x) hb hm sz (fun y h => le_of_not_ge (hz _ h))
  rw [appendSum] at hh
  rw [ext_row,vsumPerm he,appendSum]
  simp only [div_eq_mul_inv] at ht ⊢
  linarith only [hh,ht]

def seam {ν : Pt} (p : Piece B ν) := patchLoss p.l p.m

theorem panel_sum (hb : B.correct) (hs : Stock B P T S) (hI : A.Exact I) (hi : i ∈ I) :
    let p := D.p i.1
    (∑ x ∈ A.atoms i, rowDelta B (A.allSites I S).toList x) ≤
      cellPartial B i.1.val p.l p.X p.k + 10*seam p := by
  let p := D.p i.1
  dsimp only
  unfold atoms
  rw [← vsum_finset (plusNodup _ p.ok.1),sumMap]
  apply (sumCompare _ _ _ (fun x hx => A.panel_row hb hs hI hi hx)).trans
  rw [sum_add,sum_add,sumConst,natR_real]
  have h := mul_le_mul_of_nonneg_right (cell_count (P.normal _ i.1.property) p.size.large p.ok)
    (by positivity : (0:ℝ) ≤ 5000/(p.m:ℝ)^4)
  have hw : GlueSize p.l (↑(p.m+5:ℕ)) := by push_cast; exact p.wide
  have hc := corner_total (P.normal _ i.1.property) hw p.ok
  push_cast at hc
  have he : vsum p.X (cellRow B i.1.val p.l p.X p.k) =
    cellPartial B i.1.val p.l p.X p.k := rfl
  rw [he]
  unfold seam patchLoss
  simp only [div_eq_mul_inv] at h ⊢
  linarith only [h,show vsum p.X (fun x => fixedCut (corner i.1.val p.l (p.m+5) x)) ≤ 8 * (14904*((p.m:ℝ)+2)^2) by linarith only [hc,Nat.cast_nonneg (α := ℝ) p.m,sq_nonneg (p.m:ℝ)],mul_nonneg (sq_nonneg p.l) (inv_nonneg.mpr (pow_nonneg
    (Nat.cast_nonneg (α := ℝ) p.m) 4)),Nat.cast_nonneg (α := ℝ) p.m,sq_nonneg (p.m:ℝ)]

end Layout.Placement
end PlanarLJ.Recovery
