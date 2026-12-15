import LJ.Cell20
/-! Both series in (20). The first inequality holds for the full cell
tension itself. For the second, take a limit after rotating the normal. -/
namespace PlanarLJ.Analysis
open Std Lean.Grind Classical PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Existence PlanarLJ.Extraction
noncomputable section
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]


theorem boundedBoxes {root : R → R} (hr : RealField R root) {b c : R}
    {f : P R → R} (h : ∀ x, 0 ≤ f x) (hc : ∀ k, boxSum b f k ≤ c) :
    ∃ v, limit (boxSum b f) v ∧ (∀ k, boxSum b f k ≤ v) ∧ v ≤ c := by
  have mono : ∀ k, 0 ≤ k → -boxSum b f (k+1) ≤ -boxSum b f k := by
    intro k _
    have ht := sumCompare (shell b k) (fun _ => 0) f (fun p _ => h p)
    rw [sum_zero] at ht
    rw [boxSum,latticeBox,appendSum,boxSum]
    grind
  have low : ∀ k, -c ≤ -boxSum b f k := fun k => by have := hc k; grind
  obtain ⟨v,hv⟩ := decreasingLimit hr (fun k => -boxSum b f k) _ low 0 mono
  have hl : limit (boxSum b f) (-v) := by
    intro d hd
    obtain ⟨N,hN⟩ := hv d hd
    refine ⟨N,?_⟩
    intro n hn
    have := close_upper (hN n hn)
    have := close_lower (hN n hn)
    unfold close modR
    split <;> grind
  refine ⟨-v,hl,?_,by have := boundedLimit hv low; grind⟩
  intro k
  apply eventualLower hl
  refine ⟨k,?_⟩
  intro j hj
  induction j with
  | zero => rw [show k=0 by omega]; exact le_refl _
  | succ j ih =>
    by_cases h' : k ≤ j
    · have := ih h'; have := mono j (Nat.zero_le j); grind
    · rw [show k=j+1 by omega]; exact le_refl _

theorem radialSeries {B : Bulk R} {root : R → R} (hr : RealField R root)
    (hb : B.correct) :
    ∃ v, limit (boxSum B.b (radialMoment B root)) v ∧
      (∀ k, boxSum B.b (radialMoment B root) k ≤ v) ∧ v ≤ 762/100 := by
  have hp : ∀ x, 0 ≤ radialMoment B root x := fun x =>
    OrderedRing.mul_nonneg (hr.2.2.1 _ (normNonnegative x)).1 (weightNonneg B x)
  apply boundedBoxes hr hp
  intro k
  have h := positiveSubset (latticeBox B.b (k+22)) _ _ (latticeNodup hb.1 k)
    (fun _ hx => boxGrows _ (by omega : k ≤ k+22) hx) (fun p _ => hp p)
  have ht := momentCap hr hb (by omega : 22 ≤ k+22)
  have := divCancel (762:R) 100 (by grind)
  unfold boxSum at *
  grind

theorem directionalNonneg (B : Bulk R) (ν p : P R) : 0 ≤ directionalMoment B ν p :=
  OrderedRing.mul_nonneg (Compact.absBounds _).2.2 (weightNonneg B p)

theorem spunMoment {B : Bulk R} (hb : B.correct) (ν : P R) (j : Nat) :
    Eventually (fun k => boxSum B.b (directionalMoment B ν) j ≤
      boxSum B.b (directionalMoment B (spin B.b ν)) k) := by
  obtain ⟨m,hm⟩ := spunWithin hb.2.1 j
  refine ⟨m,?_⟩
  intro k hk
  have h := positiveSubset (latticeBox B.b k) _ (directionalMoment B (spin B.b ν))
    (spinNodup hb.2.1 (latticeNodup hb.1 j)) (hm k hk) (fun p _ => directionalNonneg _ _ p)
  rw [sumMap] at h
  apply le_trans _ h
  apply sumCompare
  intro p _
  simp only [directionalMoment,frozenWeight,norm2,spinDot hb.2.1]
  exact le_refl _

theorem equation20 {B : Bulk R} {root : R → R} (hr : RealField R root) (hb : B.correct)
    {ν : P R} (hu : unit ν) {c : P R → R} (hc : CellLaw B root c) :
    ∃ D M, limit (boxSum B.b (directionalMoment B ν)) D ∧
      limit (boxSum B.b (radialMoment B root)) M ∧
      4*B.b*c ν ≤ D ∧ 3*D ≤ 2*M ∧ 100*M ≤ 762 := by
  obtain ⟨M,hM,hm,hm'⟩ := radialSeries hr hb
  have hbound : ∀ j, boxSum B.b (directionalMoment B ν) j ≤ 2*M/3 := by
    intro j
    obtain ⟨i,hi⟩ := spunMoment hb ν j
    obtain ⟨k,hk⟩ := spunMoment hb (spin B.b ν) i
    let l := j+i+k
    have h1 := hi l (by unfold l; omega)
    have h2 := hi i (Nat.le_refl _)
    have h3 := hk l (by unfold l; omega)
    have h4 := positiveSubset (latticeBox B.b l) _ _ (latticeNodup hb.1 j)
      (fun _ hx => boxGrows _ (by unfold l; omega : j ≤ l) hx)
      (fun p _ => directionalNonneg B ν p)
    have h5 := threeCutoffs hr hb hu l
    have h6 := hm l
    have h7 := divCancel (2*M) 3 (by grind)
    change boxSum B.b (directionalMoment B ν) j ≤ boxSum B.b (directionalMoment B ν) l at h4
    grind
  obtain ⟨D,hD,hv,hv'⟩ := boundedBoxes hr (directionalNonneg B ν) hbound
  have h1 := divCancel (2*M) 3 (by grind)
  have h2 := divCancel (762:R) 100 (by grind)
  refine ⟨D,M,hD,hM,?_,by grind,by grind⟩
  apply Classical.byContradiction; intro h
  let d := 4*B.b*c ν-D
  have hd : 0 < d := by unfold d; grind
  have hq := Compact.halfPos (Compact.halfPos hd)
  have hv' : unit (opp ν) := (oppNorm ν).trans hu
  obtain ⟨i,hi⟩ := outgoingComparison hr hb hu (hc _ hu) hq
  obtain ⟨k,hk⟩ := outgoingComparison hr hb hv' (hc _ hv') hq
  have ha := hi (i+k) (by omega)
  have hb' := hk (i+k) (by omega)
  rw [(tensionSymmetry hr hb hc hu).2] at hb'
  have hs : boxSum B.b (outgoingCost B ν) (i+k) + boxSum B.b (outgoingCost B (opp ν)) (i+k) ≤ D := by
    apply le_trans _ (hv (i+k))
    unfold boxSum
    rw [← sum_add]
    exact sumCompare _ _ _ (fun p _ => by rw [bothNormals]; exact le_refl _)
  have := twiceHalf d
  have := twiceHalf (d/2)
  unfold d at *
  grind

end
end PlanarLJ.Analysis
