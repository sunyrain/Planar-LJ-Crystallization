import LJ.MissingBonds
/-! Frozen test for (20), keeping the exterior cutoff k, displacement
cutoff j and real cell size l independent. -/
namespace PlanarLJ.Analysis
open Std Lean.Grind Classical PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Existence PlanarLJ.Extraction
noncomputable section
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]


theorem eventuallyFinite {I : Type} (X : List I) (A : I → Nat → Prop)
    (h : ∀ x ∈ X, Eventually (A x)) : Eventually (fun k => ∀ x ∈ X, A x k) := by
  induction X with
  | nil => exact ⟨0,by simp⟩
  | cons x X ih =>
    obtain ⟨i,hi⟩ := h x List.mem_cons_self
    obtain ⟨j,hj⟩ := ih (fun _ hx => h _ (List.mem_cons_of_mem _ hx))
    refine ⟨i+j,?_⟩
    intro k hk y hy
    rcases List.mem_cons.mp hy with rfl|hm
    · exact hi _ (by omega)
    · exact hj k (by omega) _ hm

theorem frozenMissingPairs {B : Bulk R} (hb : B.correct) {ν : P R} (hu : unit ν)
    {l : R} (hl : 0 < l) {X : Config R} (hn : X.Nodup) (hf : FrozenList B ν l X) (j : Nat) :
    B.b*vsum X (fun x => vsum (latticeBox B.b j) (crossingCost B ν x)) ≤
      l*boxSum B.b (outgoingCost B ν) j + 1536 := by
  have he : B.b*vsum X (fun x => vsum (latticeBox B.b j) (crossingCost B ν x)) ≤
      l*boxSum B.b (outgoingCost B ν) j + 2*boxSum B.b (squareMoment B) j := by
    unfold boxSum
    rw [sum_switch X _ (crossingCost B ν),← sum_mul,← sum_mul,← sum_mul,← sum_add]
    apply sumCompare
    intro p hp
    exact countMissing hb hu hl hn hf (boxLattice _ _ _ hp)
  have := squareMomentBound hb j
  grind

theorem frozenPartialEstimate {B : Bulk R} (hb : B.correct) {ν : P R} (hu : unit ν)
    {l : R} (hl : 0 < l) {X : Config R} (hn : X.Nodup) (hf : FrozenList B ν l X)
    {j : Nat} (hj : 4*B.b*natR X.length*err j ≤ 1) :
    Eventually (fun k =>
      2*B.b*cellPartial B ν l X k ≤ l*boxSum B.b (outgoingCost B ν) j + 1537) := by
  obtain ⟨m,hm⟩ := eventuallyFinite X _ (fun x hx => missingRow hb hn hf hx j)
  refine ⟨m,?_⟩
  intro k hk
  have h₁ : 2*cellPartial B ν l X k ≤
      natR X.length*(4*err j) + vsum X (fun x => vsum (latticeBox B.b j) (crossingCost B ν x)) := by
    rw [cellPartial,← sum_mul,← sumConst,← sum_add]
    apply sumCompare
    intro x hx
    have h := hm k hk x hx
    have he := divCancel (vsum X (pair B x)+outsideSum B ν l x k) 2 (by grind)
    unfold outsideSum at h he
    dsimp only
    grind
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_left h₁ (Preorder.le_of_lt hb.1)
  have h₃ := frozenMissingPairs hb hu hl hn hf j
  grind

theorem cellInfEstimate {B : Bulk R} {root : R → R} (hr : RealField R root) (hb : B.correct)
    {ν : P R} (hu : unit ν) {l v : R} (hl : 0 < l) (hv : cellInf B root ν l v) :
    Eventually (fun j => 2*B.b*v ≤ l*boxSum B.b (outgoingCost B ν) j + 1537) := by
  obtain ⟨X,hx,hf⟩ := frozenCell hr hb hu hl
  obtain ⟨q,hq⟩ := hv.1 X hx
  have hq' : v ≤ q := hv.2.1 q ⟨X,hx,hq⟩
  obtain ⟨m,hm⟩ := rowTailVanish hr (4*B.b*natR X.length)
  refine ⟨m,?_⟩
  intro j hj
  obtain ⟨n,hn⟩ := frozenPartialEstimate hb hu hl hx.1 hf (hm j hj)
  have hb' : 0 < 2*B.b := by have := hb.1; grind
  have he := OrderedRing.mul_le_mul_of_nonneg_left hq' (Preorder.le_of_lt hb')
  apply le_trans he
  apply Classical.byContradiction; intro h
  let d := (2*B.b*q-(l*boxSum B.b (outgoingCost B ν) j+1537))/(2*B.b)
  have h0 : 0 < d := positiveRatio (by grind) hb'
  have h1 : 2*B.b*d = 2*B.b*q-(l*boxSum B.b (outgoingCost B ν) j+1537) := divCancel _ _ hb'
  obtain ⟨a,ha⟩ := hq d h0
  have h2 := close_lower (ha (a+n) (by omega))
  have h3 := hn (a+n) (by omega)
  have := OrderedRing.mul_pos hb' (by grind : 0 < cellPartial B ν l X (a+n) - q + d)
  grind

theorem outgoingComparison {B : Bulk R} {root : R → R} (hr : RealField R root) (hb : B.correct)
    {ν : P R} (hu : unit ν) {c : R} (hc : tension B root ν c) {d : R} (hd : 0 < d) :
    Eventually (fun j => 2*B.b*c ≤ boxSum B.b (outgoingCost B ν) j + d) := by
  obtain ⟨f,⟨L,hL,hf⟩,h⟩ := hc
  have hb' : 0 < 4*B.b := by have := hb.1; grind
  let a := d/(4*B.b)
  have ha : 0 < a := positiveRatio hd hb'
  have he : 4*B.b*a = d := divCancel _ _ hb'
  obtain ⟨M,hM⟩ := h.1 a ha
  obtain ⟨n,hn,hn'⟩ := commonTail L M
  obtain ⟨l,hl,hl'⟩ := commonTail n (3074/d)
  have hp : 0 < l := by grind
  have h1 := hM l (by grind)
  have h2 := divCancel (f l) _ hp
  have h3 := OrderedRing.mul_le_mul_of_nonneg_left h1 (Preorder.le_of_lt hp)
  have h4 := OrderedRing.mul_le_mul_of_nonneg_left h3 (Preorder.le_of_lt hb.1)
  have h5 := OrderedRing.mul_le_mul_of_nonneg_left hl' (Preorder.le_of_lt hd)
  rw [divCancel _ _ hd] at h5
  have h6 := congrArg (fun z => z*l) he
  obtain ⟨j,hj⟩ := cellInfEstimate hr hb hu hp (hf l (by grind))
  refine ⟨j,?_⟩
  intro k hk
  have := hj k hk
  dsimp only at h1 h3 h4
  rw [h2] at h4
  apply posCancel hp
  grind

theorem bothNormals (B : Bulk R) (ν p : P R) :
    outgoingCost B ν p + outgoingCost B (opp ν) p = directionalMoment B ν p := by
  have he : dot p (opp ν) = -dot p ν := by simp only [dot,opp]; grind
  simp only [outgoingCost,directionalMoment,he,modR]
  by_cases h : dot p ν = 0
  · rw [h]; grind
  split <;> split <;> split <;> grind

theorem frozenComparisonProved {B : Bulk R} {root : R → R} (hr : RealField R root)
    (hb : B.correct) {c : P R → R} (hc : CellLaw B root c) : FrozenComparison B c := by
  intro x hx ν hu d hd
  have hv : unit (opp ν) := (oppNorm ν).trans hu
  obtain ⟨i,hi⟩ := outgoingComparison hr hb hu (hc ν hu) (Compact.halfPos hd)
  obtain ⟨k,hk⟩ := outgoingComparison hr hb hv (hc _ hv) (Compact.halfPos hd)
  refine ⟨i+k,?_⟩
  intro j hj
  have h1 := hi j (by omega)
  have h2 := hk j (by omega)
  rw [(tensionSymmetry hr hb hc hu).2] at h2
  have h3 : boxSum B.b (outgoingCost B ν) j + boxSum B.b (outgoingCost B (opp ν)) j =
      boxSum B.b (directionalMoment B ν) j := by
    unfold boxSum
    rw [← sum_add]
    exact vsumCongr _ (fun p _ => bothNormals B ν p)
  have h4 := OrderedRing.mul_le_mul_of_nonneg_left (hx ν hu) (Preorder.le_of_lt hb.1)
  have h5 := twiceHalf d
  grind

theorem radiusFromCell {B : Bulk R} {root : R → R} (hr : RealField R root)
    (hb : B.correct) {c : P R → R} (hc : CellLaw B root c) {x : P R} (hx : wulff c x) :
    5000*root (norm2 x) < 7333 ∧ 15*root (norm2 x) < 22 :=
  circumradius hr hb hc (frozenComparisonProved hr hb hc) hx

end
end PlanarLJ.Analysis
