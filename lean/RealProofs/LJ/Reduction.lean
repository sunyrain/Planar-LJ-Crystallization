import LJ.Gabriel
import LJ.Selection

/-!
What would suffice to prove the target? This module proves a conditional
implication. Neither the compactness theorem nor the energy inequalities
are added as axioms. Their exact position as arguments is visible below.
-/
namespace PlanarLJ.Model
open Std Lean.Grind
open PlanarLJ.Extraction PlanarLJ.Analysis
noncomputable section
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

def excess (B : Bulk R) (root : R → R) (F : Nat → R) (n : Nat) : R :=
  (F n - natR n * eStar B) / root (natR n)

def leading (B : Bulk R) (root : R → R) (S : Surface R) : R :=
  2 * root (S.A * B.b)

structure Profile (R : Type) where
  e : R
  outside : R
  variation : R

/-- An explicit list of UNPROVED obligations. A profile relation must be
    supplied and the estimates must be proved for that same relation. -/
structure Obligations (B : Bulk R) (root : R → R) (S : Surface R) (F : Nat → R) where
  M : R
  profiles : (Nat → Config R) → (Nat → Nat) → Profile R → Prop
  radius : (1000000*2840913) * M ≤ 1453487 * 2840913 + 33952 * 1000000
  compactness : ∀ X, GroundSequence B F X → ∀ f, Increasing f → ∀ e,
    limit (fun j => excess B root F (f j)) e → 0 ≤ e → e ≤ Grid.upperC B →
    ∃ g a, Increasing g ∧ a.e = e ∧ profiles X (fun j => f (g j)) a
  nonnegative : ∀ X h a, profiles X h a → 0 ≤ a.variation
  atomicLower : ∀ X h a, profiles X h a → 6*a.outside + a.variation ≤ 6*a.e
  geometricLower : ∀ X h a, profiles X h a →
    10*leading B root S ≤ 10*a.outside + M*a.variation
  recovery : ∀ h : Nat → Nat, Increasing h → ∀ e,
    limit (fun j => excess B root F (h j)) e → e ≤ leading B root S
  rigidity : ∀ X h a, profiles X h a → a.variation = 0 → a.outside = leading B root S →
    ∃ (p : Nat → P R) (u : P R), unit u ∧ jointAlong B root S X h p u
  vacuum : ∀ X h a, profiles X h a → a.e = leading B root S →
    ∀ p u, unit u → jointAlong B root S X h p u →
      VacuumSparse root X h p (crystal B root S.c S.A u)

theorem increaseComp {f g : Nat → Nat} (hf : Increasing f) (hg : Increasing g) :
    Increasing (fun j => f (g j)) := by
  have aux : ∀ i k : Nat, i < k → f i < f k := by
    intro i k h
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases h' : i = k
      · subst i
        exact hf k
      · exact Nat.lt_trans (ih (by omega)) (hf k)
  intro j
  exact aux _ _ (hg j)

variable {B : Bulk R} {root : R → R} {S : Surface R} {F : Nat → R}

theorem extractProfile (hr : RealField R root) (hb : B.correct)
    (hm : ∀ n, minimum B n (F n)) (hbulk : sharpBulk B)
    (H : Obligations B root S F) {X : Nat → Config R} (hx : GroundSequence B F X)
    {f : Nat → Nat} (hf : Increasing f) :
    ∃ g a, Increasing g ∧ H.profiles X (fun j => f (g j)) a ∧
      limit (fun j => excess B root F (f (g j))) a.e := by
  obtain ⟨g,e,hg,he,h0,h1⟩ := energyExtraction hr hb hm hbulk hf
  obtain ⟨k,a,hk,ha,hp⟩ := H.compactness X hx _ (increaseComp hf hg) e he h0 h1
  refine ⟨fun j => g (k j),a,increaseComp hg hk,hp,?_⟩
  rw [ha]
  exact along he hk

theorem saturation (H : Obligations B root S F) {X : Nat → Config R}
    {h : Nat → Nat} {a : Profile R} (hi : Increasing h) (hp : H.profiles X h a)
    (hl : limit (fun j => excess B root F (h j)) a.e) :
    a.variation = 0 ∧ a.e = leading B root S ∧ a.outside = leading B root S := by
  exact Selection.select H.radius (H.nonnegative X h a hp)
    (H.atomicLower X h a hp) (H.geometricLower X h a hp)
    (H.recovery h hi a.e hl)

theorem expandFrom (hr : RealField R root) (hb : B.correct) (hm : ∀ n, minimum B n (F n))
    (hbulk : sharpBulk B) (H : Obligations B root S F) :
    expansion B root S F := by
  let X := fun n => Classical.choose (hm n).1
  have hx : GroundSequence B F X := fun n => Classical.choose_spec (hm n).1
  intro d hd
  apply subseqCriterion
  intro f hf
  obtain ⟨g,a,hg,hp,hl⟩ := extractProfile hr hb hm hbulk H hx hf
  have sat := saturation H (increaseComp hf hg) hp hl
  rw [sat.2.1] at hl
  exact ⟨g,hg,hl d hd⟩

theorem shapeFrom (hr : RealField R root) (hb : B.correct) (hm : ∀ n, minimum B n (F n))
    (hbulk : sharpBulk B) (hs : S.correct B root) (hc : InteriorBound S.c)
    (H : Obligations B root S F) {X : Nat → Config R}
    (hx : GroundSequence B F X) : shape B root S X := by
  intro d hd
  apply subseqCriterion
  intro f hf
  obtain ⟨g,a,hg,hp,hl⟩ := extractProfile hr hb hm hbulk H hx hf
  obtain ⟨ht,he,ho⟩ := saturation H (increaseComp hf hg) hp hl
  obtain ⟨p,u,hu,hj⟩ := H.rigidity X _ a hp ht ho
  have hv := H.vacuum X _ a hp he p u hu hj
  obtain ⟨N,hN⟩ := fullHausdorff hr hb hs hc hm hu hx (increaseComp hf hg) hj hv d hd
  exact ⟨g,hg,N,fun j hj' => ⟨p j,u,hu,hN j hj'⟩⟩

theorem jointFrom (hr : RealField R root) (hb : B.correct) (hm : ∀ n, minimum B n (F n))
    (hbulk : sharpBulk B) (H : Obligations B root S F) {X : Nat → Config R}
    (hx : GroundSequence B F X) : joint B root S X := by
  intro f hf
  obtain ⟨g,a,hg,hp,hl⟩ := extractProfile hr hb hm hbulk H hx hf
  obtain ⟨ht,_,ho⟩ := saturation H (increaseComp hf hg) hp hl
  obtain ⟨p,u,hu,hj⟩ := H.rigidity X _ a hp ht ho
  exact ⟨g,p,u,hg,hu,hj⟩

/-- Each statement is open. In particular the energy lower bound and
the interior estimate must be proved, even if different methods are used. -/
def MissingAnalysis : Prop :=
  ∀ (K : Type) [Field K] [LE K] [LT K] [LawfulOrderLT K]
    [IsLinearOrder K] [OrderedRing K] (root : K → K), RealField K root →
      Packing11 K ∧
      ∀ B : Bulk K, B.correct → ∀ F : Nat → K, (∀ n, minimum B n (F n)) →
        (∀ n, F n - natR n * eStar B ≤ Grid.upperC B * root (natR n)) →
        Nonempty (Comparison B root) ∧
        (sharpBulk B → ∀ c, CellLaw B root c → InteriorBound c ∧
          ∀ A, (Surface.mk c A).correct B root → Nonempty (Obligations B root ⟨c,A⟩ F))

/-- A conditional reduction. The main proof has to establish MissingAnalysis
or supply an alternative derivation of MainTarget. -/
theorem reduceTarget : MissingAnalysis → MainTarget := by
  intro pending K _ _ _ _ _ _ root hr
  obtain ⟨B,hB⟩ := bulkExists hr
  obtain ⟨F,hm⟩ := Existence.minimumSequence hr hB
  obtain ⟨hnear,hnext⟩ := pending K root hr
  have hpack := packingFrom11 hr hnear
  obtain ⟨⟨k⟩,hrest⟩ := hnext B hB F hm (Grid.surfaceUpper hr hB hm)
  have hbulk := finiteSharp hr hB hnear k
  obtain ⟨c,hc⟩ := cellLawExists hr hB hbulk
  obtain ⟨hi,hprof⟩ := hrest hbulk c hc
  obtain ⟨A,hS⟩ := surfaceCorrect hr hc hi
  obtain ⟨H⟩ := hprof A hS
  exact ⟨B,⟨c,A⟩,F,hB,hS,hm,
    fun n _ hx he => separation82 hr hB hpack (hm n) hx he,
    expandFrom hr hB hm hbulk H,fun _ hx =>
      ⟨shapeFrom hr hB hm hbulk hS hi H hx,jointFrom hr hB hm hbulk H hx⟩⟩

end
end PlanarLJ.Model
