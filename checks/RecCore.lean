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

/-- A point in another panel or the base is at distance at least one
from a panel atom. In the only close case both lie on the same lattice. -/
theorem separation (hb : B.correct) (hs : Stock B P T S) (hI : A.Exact I) :
    PlanarLJ.Analysis.Sep (855/1000) (A.allSites I S).toList := by
  have one (i) (hi : i ∈ I) (x y) (hx : x ∈ A.atoms i) (hy : y ∈ A.allSites I S)
      (hne : x ≠ y) : (855/1000:ℝ)*(855/1000) ≤ d2 x y := by
    obtain ⟨u,hu,rfl⟩ := A.atom.mp hx
    by_cases ho : y ∈ A.atoms i
    · obtain ⟨v,hv,rfl⟩ := A.atom.mp ho
      have hn : u ≠ v := fun he => hne (by rw [he])
      rw [shifted]
      linarith only [(D.p i.1).ok.2.2.2 u v (Or.inl hu) (Or.inl hv) hn]
    by_cases hd : d2 (plusP (A.z i) u) y ≤ ((D.p i.1).m:ℝ)*(D.p i.1).m
    · have h := A.local_grid hi hI hy (A.near_box
        (A.local_box.mpr ((D.p i.1).ok.2.1 _ hu)) hd) ho
      linarith only [latticeSep hb.2.1 (A.frozen hu h.2 hd) ((hs _).mp h.1).1 hne]
    nlinarith only [hd,(D.p i.1).size.mlo]
  refine ⟨Finset.nodup_toList _,?_⟩
  intro x hx y hy hn
  rw [Finset.mem_toList] at hx hy
  rcases Finset.mem_union.mp hx with hk|ha
  · rcases Finset.mem_union.mp hy with hk'|ha
    · linarith only [latticeSep hb.2.1 ((hs _).mp (A.kept.mp hk).1).1
        ((hs _).mp (A.kept.mp hk').1).1 hn]
    obtain ⟨i,hi,h⟩ := Finset.mem_biUnion.mp ha
    rw [distSymm]
    exact one _ hi _ _ h hx hn.symm
  obtain ⟨i,hi,h⟩ := Finset.mem_biUnion.mp ha
  exact one _ hi _ _ h hy hn

/-- All changes are in a shell of fixed width for the chosen pattern. -/
theorem core (hs : Stock B P T S) (hI : A.Exact I) :
    let H := D.L/P.r
    (∀ x ∈ dilateP P (T-H), x ∈ A.allSites I S ↔ Lattice B.b x) ∧
      ∀ x ∈ A.allSites I S, x ∈ dilateP P (T+H) := by
  let H := D.L/P.r
  have h (w) (hw : w ∈ P.F) : D.L ≤ H*P.c w := by
    have hp : 0 ≤ H := div_nonneg (by linarith [D.long]) P.hr.le
    have he := mul_le_mul_of_nonneg_left (P.price _ hw).1 hp
    rwa [show H*P.r = D.L from div_mul_cancel₀ _ P.hr.ne'] at he
  have hno (x) (hx : x ∈ dilateP P (T-H)) (i : Slot P) : ¬ A.box i x := by
    intro hi
    linarith only [hx _ i.1.property,h _ i.1.property,D.bound i.1,D.long,
      (A.normal i).1,((A.coordinates i x).mp hi).1.1]
  constructor
  · intro x hx
    constructor
    · intro hy
      rcases Finset.mem_union.mp hy with hk|ha
      · exact ((hs x).mp (A.kept.mp hk).1).1
      obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp ha
      exact (hno x hx i (A.atom_box hi)).elim
    intro hl
    apply Finset.mem_union_left
    refine A.kept.mpr ⟨(hs _).mpr ⟨hl,?_⟩,fun i _ => hno x hx i⟩
    intro w hw
    linarith only [hx _ hw,h _ hw,D.long]
  intro x hx w hw
  rcases Finset.mem_union.mp hx with hk|ha
  · linarith only [((hs x).mp (A.kept.mp hk).1).2 _ hw,h _ hw,D.long]
  obtain ⟨i,hi,hi'⟩ := Finset.mem_biUnion.mp ha
  by_cases he : w = i.1.val
  · subst w
    linarith only [h _ hw,D.bound i.1,D.long,(A.normal i).2,
      ((A.coordinates i x).mp (A.atom_box hi')).1.2]
  linarith only [h _ hw,D.long,A.clear ((hI i).mp hi) (A.inside (A.atom_box hi')) hw he]

end Layout.Placement
end PlanarLJ.Recovery
