import RecBelt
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
def Stock (B : Bulk ℝ) (P : Poly) (T : ℝ) (S : Finset Pt) :=
  ∀ x, x ∈ S ↔ Lattice B.b x ∧ x ∈ dilateP P T

def Exact (I : Finset (Slot P)) := ∀ i, i ∈ I ↔ A.legal i

def atoms (i : Slot P) := ((D.p i.1).X.map (plusP (A.z i))).toFinset
def keep (I : Finset (Slot P)) (S : Finset Pt) := S.filter (fun x => ∀ i ∈ I, ¬ A.box i x)
def allSites (I : Finset (Slot P)) (S : Finset Pt) :=
  A.keep I S ∪ I.biUnion A.atoms

theorem atom : x ∈ A.atoms i ↔ ∃ u ∈ (D.p i.1).X, plusP (A.z i) u = x := by
  simp [atoms]

theorem kept : x ∈ A.keep I S ↔ x ∈ S ∧ ∀ i ∈ I, ¬ A.box i x := Finset.mem_filter

theorem placed (hi : i ∈ I) (hx : x ∈ (D.p i.1).X) : plusP (A.z i) x ∈ A.allSites I S :=
  Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,hi,(A.atom).mpr ⟨x,hx,rfl⟩⟩)

theorem local_box : A.box i (plusP (A.z i) x) ↔ inSquare i.1.val (D.p i.1).l x := by
  simp [box,csub,plusP]

theorem atom_box (h : x ∈ A.atoms i) : A.box i x := by
  obtain ⟨y,hy,rfl⟩ := A.atom.mp h
  exact A.local_box.mpr ((D.p i.1).ok.2.1 _ hy)

theorem local_grid (hi : i ∈ I) (hI : A.Exact I)
    (h : x ∈ A.allSites I S) (hx : A.wide i x) (ho : x ∉ A.atoms i) :
    x ∈ S ∧ ¬ A.box i x := by
  rcases Finset.mem_union.mp h with hr|ha
  · exact ⟨(A.kept.mp hr).1,(A.kept.mp hr).2 _ hi⟩
  obtain ⟨j,_,hj'⟩ := Finset.mem_biUnion.mp ha
  have he := A.unique_box ((hI i).mp hi) hx (A.inside (A.atom_box hj'))
  exact (ho (he.symm ▸ hj')).elim

theorem outside_frozen {ν u v : Pt} {l m : ℝ}
    (hu : unit ν) (hg : GlueSize l m) (hy : ¬inSquare ν l v)
    (hd : d2 u v ≤ m*m) : ¬interiorBox Real.sqrt ν l u := by
  obtain ⟨h,k⟩ := projections (frame hu) (by linarith [hg.mlo]) hd
  simp only [interiorBox,abs_modR]
  rintro ⟨hn,ht⟩
  apply hy
  unfold inSquare inInterval
  refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> linarith only [h,k,hn,ht,hg.collar,
    le_abs_self (dot u ν),neg_le_abs (dot u ν),le_abs_self (cross ν u),neg_le_abs (cross ν u)]

theorem shifted (z u v : Pt) : d2 (plusP z u) (plusP z v) = d2 u v := by
  simp [d2,csub,plusP]

theorem unshift (z u : Pt) : plusP z (csub u z) = u := by ext <;> simp [plusP,csub]

theorem frozen (hx : x ∈ (D.p i.1).X) (ho : ¬ A.box i y)
    (hd : d2 (plusP (A.z i) x) y ≤ ((D.p i.1).m:ℝ)*(D.p i.1).m) :
    Lattice B.b (plusP (A.z i) x) := by
  have h := outside_frozen (u := x) (P.normal _ i.1.property) (D.p i.1).size
    (v := csub y (A.z i)) ho (by rw [← shifted (A.z i),unshift]; exact hd)
  exact latticePlus (A.lattice i) (referenceLattice (((D.p i.1).ok.2.2.1 x
    ((D.p i.1).ok.2.1 _ hx) h).mp hx))

theorem outside_attract (hb : B.correct) (hs : Stock B P T S) (hI : A.Exact I)
    (hi : i ∈ I) (hx : x ∈ (D.p i.1).X) (hy : y ∈ A.allSites I S)
    (ho : y ∉ A.atoms i) : pair B (plusP (A.z i) x) y ≤ 0 := by
  by_cases hd : d2 (plusP (A.z i) x) y ≤ ((D.p i.1).m:ℝ)*(D.p i.1).m
  · have h := A.local_grid hi hI hy (A.near_box
      (A.local_box.mpr ((D.p i.1).ok.2.1 x hx)) hd) ho
    exact latticeAttract hb (A.frozen hx h.2 hd) ((hs _).mp h.1).1
  apply attract_unit hb
  nlinarith only [hd,(D.p i.1).size.mlo]

theorem keep_attract (hb : B.correct) (hs : Stock B P T S) (hx : x ∈ A.keep I S)
    (hy : y ∈ A.allSites I S) : pair B x y ≤ 0 := by
  have hl := ((hs _).mp (A.kept.mp hx).1).1
  rcases Finset.mem_union.mp hy with hy|hy
  · exact latticeAttract hb hl ((hs _).mp (A.kept.mp hy).1).1
  obtain ⟨i,hi,hy⟩ := Finset.mem_biUnion.mp hy
  obtain ⟨u,hu,rfl⟩ := A.atom.mp hy
  rw [pairSymm]
  by_cases hd : d2 (plusP (A.z i) u) x ≤ ((D.p i.1).m:ℝ)*(D.p i.1).m
  · exact latticeAttract hb (A.frozen hu ((A.kept.mp hx).2 _ hi) hd) hl
  apply attract_unit hb
  nlinarith only [hd,(D.p i.1).size.mlo]

/-- A removed lattice point has a full cutoff radius between it and every
retained exterior point. The outward rounding of the centre is used here. -/
theorem depth (hs : Stock B P T S) (hy : y ∈ S) (ho : y ∉ A.allSites I S)
    (hi : i ∈ I) (hb : A.box i y) (hx : x ∈ A.keep I S) :
    ((D.p i.1).m:ℝ)*(D.p i.1).m ≤ d2 y x := by
  by_contra! hd
  have hn := outside_frozen (P.normal _ i.1.property) (D.p i.1).size
    (u := csub y (A.z i)) (v := csub x (A.z i)) ((A.kept.mp hx).2 _ hi)
    (by rw [← shifted (A.z i),unshift,unshift]; exact hd.le)
  apply ho
  have h := (hs _).mp hy
  have hr : referenceSite B i.1.val (csub y (A.z i)) := by
    refine ⟨latticeToBox (latticeDiff h.1 (A.lattice i)),?_⟩
    rw [show dot (csub y (A.z i)) i.1.val = dot y i.1.val-dot (A.z i) i.1.val by
      unfold dot csub; ring]
    linarith only [h.2 _ i.1.property,(A.normal i).1]
  have ha := A.placed (S := S) hi (((D.p i.1).ok.2.2.1 _ hb hn).mpr hr)
  rwa [unshift] at ha

end Layout.Placement
end PlanarLJ.Recovery
