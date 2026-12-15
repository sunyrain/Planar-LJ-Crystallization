import LJ.NearPacking
import LJ.SharpRatio

/-! Geometric justification of the near-unit triples in labelWitness.
Every such triple with the prescribed orientation has a strictly empty
circumdisk, even at the weaker separation threshold 0.82. -/
namespace PlanarLJ.Analysis
open Std Lean.Grind Classical PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Existence PlanarLJ.Extraction
noncomputable section
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

def Wide (X : Config R) : Prop :=
  ∀ a ∈ X, ∀ b ∈ X, a ≠ b → 82^2 < (100:R)^2 * d2 a b

def turn (a b c : P R) := cross (csub b a) (csub c a)

def OpenTri (a b c z : P R) : Prop :=
  leftOf a b z ∧ leftOf b c z ∧ leftOf c a z

def Plane (f : P R → R) : Prop :=
  ∃ u v w : R, ∀ x : P R, f x = u*x.1+v*x.2+w

def Through (o a b c : P R) : Prop := d2 o a = d2 o b ∧ d2 o a = d2 o c

def EmptyDisk (X : Config R) (o a b c : P R) : Prop :=
  Through o a b c ∧ ∀ z ∈ X, z ≠ a → z ≠ b → z ≠ c → d2 o a < d2 o z

def GoodTriple (X : Config R) (a b c : P R) : Prop :=
  a ∈ X ∧ b ∈ X ∧ c ∈ X ∧ leftOf a b c ∧ bond a b ∧ bond b c ∧ bond c a

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in

theorem turnCyc (a b c : P R) : turn b c a = turn a b c := by
  unfold turn cross csub
  simp only
  grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in

theorem turnFlip (a b c : P R) : turn a c b = -turn a b c := by
  unfold turn cross csub
  simp only
  grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in

theorem planeAverage {f : P R → R} (hf : Plane f) (a b c z : P R) :
    turn a b c * f z =
      turn b c z * f a + turn c a z * f b + turn a b z * f c := by
  obtain ⟨u,v,w,h⟩ := hf
  rw [h z,h a,h b,h c]
  unfold turn cross csub
  simp only
  grind

theorem solveCenter {a b c : P R} (ht : leftOf a b c) : ∃ o, Through o a b c := by
  let u := norm2 b - norm2 a
  let v := norm2 c - norm2 a
  let r := 2 * turn a b c
  let s := u*(c.2-a.2) - v*(b.2-a.2)
  let t := v*(b.1-a.1) - u*(c.1-a.1)
  have hr : 0 < r := by change 0 < turn a b c at ht; unfold r; grind
  let o : P R := (s/r,t/r)
  have hx : r*o.1 = s := divCancel _ _ hr
  have hy : r*o.2 = t := divCancel _ _ hr
  have h1 : 2*(o.1*(b.1-a.1)+o.2*(b.2-a.2)) = u := by
    apply cancelEq hr
    have p := congrArg (fun q => q*(b.1-a.1)) hx
    have q := congrArg (fun q => q*(b.2-a.2)) hy
    have h : r*u = 2*(s*(b.1-a.1)+t*(b.2-a.2)) := by
      unfold r s t turn cross csub
      simp only
      grind
    grind
  have h2 : 2*(o.1*(c.1-a.1)+o.2*(c.2-a.2)) = v := by
    apply cancelEq hr
    have p := congrArg (fun q => q*(c.1-a.1)) hx
    have q := congrArg (fun q => q*(c.2-a.2)) hy
    have h : r*v = 2*(s*(c.1-a.1)+t*(c.2-a.2)) := by
      unfold r s t turn cross csub
      simp only
      grind
    grind
  refine ⟨o,?_⟩
  unfold u at h1
  unfold v at h2
  unfold Through d2 norm2 dot csub
  unfold norm2 dot at h1 h2
  simp only
  grind

def sideTest (a b z : P R) : R := dot (csub a z) (csub b z)

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in

theorem sideFormula (a b z : P R) :
    2 * sideTest a b z = d2 a z + d2 b z - d2 a b := by
  unfold d2 sideTest norm2 dot csub
  simp only
  grind

theorem diameterFree {X : Config R} (hw : Wide X) {a b z : P R} (ha : a ∈ X)
    (hb : b ∈ X) (hz : z ∈ X) (h : bond a b) (h1 : z ≠ a) (h2 : z ≠ b) :
    0 < sideTest a b z := by
  have h3 := hw a ha z hz (Ne.symm h1)
  have h4 := hw b hb z hz (Ne.symm h2)
  have h5 := sideFormula a b z
  have h6 := h.2
  grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in

theorem sidePlane (o a b : P R) :
    Plane (fun z => sideTest a b z + (d2 o a - d2 o z)) := by
  refine ⟨2*o.1-a.1-b.1,2*o.2-a.2-b.2,dot a b+d2 o a-norm2 o,?_⟩
  intro x
  unfold sideTest d2 norm2 dot csub
  simp only
  grind

theorem directSide {a b c o z : P R} (ht : leftOf a b c) (hc : Through o a b c)
    (hb : bond a b) (hi : bond b c) (hj : bond c a)
    (hp : 0 < sideTest a b z) (hd : d2 o z ≤ d2 o a) : leftOf a b z := by
  have h := planeAverage (sidePlane o a b) a b c z
  have h0 : sideTest a b a = 0 := by unfold sideTest dot csub; simp only; grind
  have h1 : sideTest a b b = 0 := by unfold sideTest dot csub; simp only; grind
  obtain ⟨h2,h3⟩ := hc
  rw [h0,h1,← h2,← h3] at h
  have h4 := sideFormula a b c
  rw [distSymm a c] at h4
  have h5 : 0 < sideTest a b c := by
    have := hb.2
    have := hi.1
    have := hj.1
    grind
  change 0 < turn a b c at ht
  change 0 < turn a b z
  have h6 := OrderedRing.mul_pos ht (by grind : 0 < sideTest a b z + (d2 o a - d2 o z))
  apply Classical.byContradiction
  intro hn
  have h7 := OrderedRing.mul_le_mul_of_nonneg_right (by grind : turn a b z ≤ 0)
    (Preorder.le_of_lt h5)
  grind

omit [LE R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem leftCyc {a b c : P R} (h : leftOf a b c) : leftOf b c a := by
  change 0 < turn b c a
  rw [turnCyc]
  exact h

omit [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem goodCyc {X : Config R} {a b c : P R} (h : GoodTriple X a b c) :
    GoodTriple X b c a := by
  obtain ⟨ha,hb,hc,ht,h1,h2,h3⟩ := h
  exact ⟨hb,hc,ha,leftCyc ht,h2,h3,h1⟩

theorem insidePositive {a b c z : P R} {f : P R → R}
    (h : leftOf a b c) (hz : OpenTri a b c z) (hf : Plane f)
    (ha : 0 < f a) (hb : 0 ≤ f b) (hc : 0 ≤ f c) : 0 < f z := by
  have h1 := OrderedRing.mul_pos (show 0 < turn b c z from hz.2.1) ha
  have h2 := OrderedRing.mul_nonneg (Preorder.le_of_lt (show 0 < turn c a z from hz.2.2)) hb
  have h3 := OrderedRing.mul_nonneg (Preorder.le_of_lt (show 0 < turn a b z from hz.1)) hc
  have h4 := planeAverage hf a b c z
  apply Classical.byContradiction
  intro hn
  have h5 := OrderedRing.mul_le_mul_of_nonneg_left (by grind : f z ≤ 0)
    (Preorder.le_of_lt (show 0 < turn a b c from h))
  grind

theorem noInterior {X : Config R} (hw : Wide X) {a b c : P R} (hg : GoodTriple X a b c)
    {z : P R} (hz : z ∈ X) (ha' : z ≠ a) (hb' : z ≠ b) (hc' : z ≠ c) :
    ¬OpenTri a b c z := by
  intro hz'
  obtain ⟨ha,hb,hc,ht,h1,_,h3⟩ := hg
  let f := fun p => sideTest a p z
  have hfa : 0 < f a := squarePos a z (Ne.symm ha')
  have hfb : 0 < f b := diameterFree hw ha hb hz h1 ha' hb'
  have hfc : 0 < f c := by
    have he : sideTest a c z = sideTest c a z := by unfold sideTest dot; grind
    unfold f
    rw [he]
    exact diameterFree hw hc ha hz h3 hc' ha'
  have ph : Plane f := by
    refine ⟨a.1-z.1,a.2-z.2,-dot (csub a z) z,?_⟩
    intro p
    unfold f sideTest dot csub
    simp only
    grind
  have hp := insidePositive ht hz' ph hfa (Preorder.le_of_lt hfb) (Preorder.le_of_lt hfc)
  unfold f sideTest dot csub at hp
  simp only at hp
  grind

theorem strictDisk {X : Config R} (hw : Wide X) {a b c o : P R} (hg : GoodTriple X a b c)
    (ho : Through o a b c) : EmptyDisk X o a b c := by
  refine ⟨ho,?_⟩
  intro z hz ha hb hc
  apply Classical.byContradiction
  intro hn
  apply noInterior hw hg hz ha hb hc
  obtain ⟨h1,h2,h3,ht,u,v,w⟩ := hg
  have h4 := diameterFree hw h1 h2 hz u ha hb
  have h5 := diameterFree hw h2 h3 hz v hb hc
  have h6 := diameterFree hw h3 h1 hz w hc ha
  have ⟨h7,h8⟩ := ho
  exact ⟨directSide ht ho u v w h4 (by grind),
    directSide (leftCyc ht) ⟨h7.symm.trans h8,h7.symm⟩ v w u h5 (by grind),
    directSide (leftCyc (leftCyc ht)) ⟨h8.symm,h8.symm.trans h7⟩ w u v h6 (by grind)⟩

theorem goodEmptyDisk {X : Config R} (hw : Wide X) {a b c : P R} (hg : GoodTriple X a b c) :
    ∃ o, EmptyDisk X o a b c := by
  obtain ⟨o,ho⟩ := solveCenter hg.2.2.2.1
  exact ⟨o,strictDisk hw hg ho⟩

end
end PlanarLJ.Analysis
