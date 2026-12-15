import LJ.Triangles

/-! Independence of the witness and of the chosen empty-circle face
on the open interiors used by the orientation label. -/
namespace PlanarLJ.Analysis
open Std Lean.Grind Classical PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Existence PlanarLJ.Extraction
noncomputable section
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

omit [OrderedRing R] in
theorem emptyMin {X : Config R} {o a b c z : P R} (h : EmptyDisk X o a b c)
    (hz : z ∈ X) : d2 o a ≤ d2 o z := by
  have h1 := h.1.1
  have h2 := h.1.2
  by_cases ha : z = a
  · rw [ha]; exact le_refl _
  by_cases hb : z = b
  · rw [hb,h1]; exact le_refl _
  by_cases hc : z = c
  · rw [hc,h2]; exact le_refl _
  exact Preorder.le_of_lt (h.2 z hz ha hb hc)

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in

theorem circlesPlane (o p : P R) (u v : R) :
    Plane (fun x => (d2 o x-u) - (d2 p x-v)) := by
  refine ⟨2*(p.1-o.1),2*(p.2-o.2),norm2 o-norm2 p-u+v,?_⟩
  intro x
  unfold d2 norm2 dot csub
  simp only
  grind

theorem commonVertex {X : Config R} (hw : Wide X) {a b c d e f z : P R}
    (hu : GoodTriple X a b c) (hv : GoodTriple X d e f)
    (hz : OpenTri a b c z) (hz' : OpenTri d e f z) :
    a = d ∨ a = e ∨ a = f := by
  obtain ⟨o,ho⟩ := goodEmptyDisk hw hu
  obtain ⟨p,hp⟩ := goodEmptyDisk hw hv
  by_cases h : a = d
  · exact Or.inl h
  by_cases h' : a = e
  · exact Or.inr (Or.inl h')
  by_cases h'' : a = f
  · exact Or.inr (Or.inr h'')
  exfalso
  obtain ⟨ha,hb,hc,ht,_⟩ := hu
  obtain ⟨hd,he,hf,ht',_⟩ := hv
  have ha' := hp.2 _ ha h h' h''
  have hb' := emptyMin hp hb
  have hc' := emptyMin hp hc
  have hd' := emptyMin ho hd
  have he' := emptyMin ho he
  have hf' := emptyMin ho hf
  have ⟨h1,h2⟩ := ho.1
  have ⟨h3,h4⟩ := hp.1
  let g := fun x => (d2 p x-d2 p d) - (d2 o x-d2 o a)
  have hg : Plane g := circlesPlane p o _ _
  have hpos := insidePositive ht hz hg (by unfold g; grind) (by unfold g; grind) (by unfold g; grind)
  have hh := planeAverage hg d e f z
  have q1 := OrderedRing.mul_pos (show 0 < turn d e f from ht') hpos
  have q2 := OrderedRing.mul_le_mul_of_nonneg_left (by unfold g; grind : g d ≤ 0)
    (Preorder.le_of_lt (show 0 < turn e f z from hz'.2.1))
  have q3 := OrderedRing.mul_le_mul_of_nonneg_left (by unfold g; grind : g e ≤ 0)
    (Preorder.le_of_lt (show 0 < turn f d z from hz'.2.2))
  have q4 := OrderedRing.mul_le_mul_of_nonneg_left (by unfold g; grind : g f ≤ 0)
    (Preorder.le_of_lt (show 0 < turn d e z from hz'.1))
  grind

theorem leftNeq {a b c : P R} (ht : leftOf a b c) : a ≠ b := by
  intro h
  subst b
  unfold leftOf cross csub at ht
  simp only at ht
  grind

theorem sameTriple {X : Config R} (hw : Wide X) {a b c d e f z : P R}
    (hu : GoodTriple X a b c) (hv : GoodTriple X d e f)
    (hz : OpenTri a b c z) (hz' : OpenTri d e f z)
    (hab : lex a b) (hac : lex a c) (hde : lex d e) (hdf : lex d f) :
    a = d ∧ b = e ∧ c = f := by
  have h1 := commonVertex hw hu hv hz hz'
  have h2 := commonVertex hw hv hu hz' hz
  have h3 : a = d := by
    unfold lex at *
    grind
  subst d
  have h4 := commonVertex hw (goodCyc hu) hv ⟨hz.2.1,hz.2.2,hz.1⟩ hz'
  have h5 := commonVertex hw (goodCyc (goodCyc hu)) hv ⟨hz.2.2,hz.1,hz.2.1⟩ hz'
  have ht := hu.2.2.2.1
  have ht' := hv.2.2.2.1
  have h6 := leftNeq ht
  have h7 := leftNeq (leftCyc ht)
  have h8 := leftNeq (leftCyc (leftCyc ht))
  have h9 := turnFlip a b c
  change 0 < turn a b c at ht
  change 0 < turn a e f at ht'
  grind

def unscale (root : R → R) (n : Nat) (p z : P R) : P R :=
  scale (root (natR n)) (z.1+p.1,z.2+p.2)

theorem pullLeft {root : R → R} (hr : RealField R root) {n : Nat} (hn : 0 < n)
    {a b p z : P R} (h : leftOf (relocate root n p a) (relocate root n p b) z) :
    leftOf a b (unscale root n p z) := by
  let t := root (natR n)
  have ht : 0 < t := rootPos hr (natPos hn)
  have hu := divCancel 1 _ ht
  have hp := OrderedRing.mul_pos ht ht
  have hh (x : P R) : t*(relocate root n p x).1 = x.1 - t*p.1 ∧
       t*(relocate root n p x).2 = x.2 - t*p.2 := by
    change t*(1/t*x.1-p.1) = _ ∧ t*(1/t*x.2-p.2) = _
    have := congrArg (fun u => u*x.1) hu
    have := congrArg (fun u => u*x.2) hu
    grind
  have e1 := hh a
  have e2 := hh b
  have e3 : t*((relocate root n p b).1-(relocate root n p a).1) = b.1-a.1 := by grind
  have e4 : t*((relocate root n p b).2-(relocate root n p a).2) = b.2-a.2 := by grind
  have e5 : t*(z.1-(relocate root n p a).1) = (unscale root n p z).1-a.1 := by
    change _ = t*(z.1+p.1)-a.1
    grind
  have e6 : t*(z.2-(relocate root n p a).2) = (unscale root n p z).2-a.2 := by
    change _ = t*(z.2+p.2)-a.2
    grind
  have h1 := OrderedRing.mul_pos hp h
  unfold leftOf cross csub at *
  simp only at h1 ⊢
  rw [← e3,← e4,← e5,← e6]
  grind

theorem labelUnique {root : R → R} (hr : RealField R root) {n : Nat} (hn : 0 < n)
    {X : Config R} (hw : Wide X) {p z u v : P R}
    (hu : labelWitness root n p X z u) (hv : labelWitness root n p X z v) : u = v := by
  obtain ⟨a,ha,b,hb,c,hc,hab,hac,ht,h1,h2,h3,ha',hb',hc',rfl⟩ := hu
  obtain ⟨d,hd,e,he,f,hf,hde,hdf,ht',h4,h5,h6,hd',he',hf',rfl⟩ := hv
  have h := sameTriple hw (a := a) (b := b) (c := c) (d := d) (e := e) (f := f)
    (z := unscale root n p z)
    ⟨ha,hb,hc,ht,h1,h2,h3⟩ ⟨hd,he,hf,ht',h4,h5,h6⟩
    ⟨pullLeft hr hn ha',pullLeft hr hn hb',pullLeft hr hn hc'⟩
    ⟨pullLeft hr hn hd',pullLeft hr hn he',pullLeft hr hn hf'⟩ hab hac hde hdf
  rw [h.1,h.2.1]

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in

theorem normRot (x y : P R) : norm2 (rot x y) = norm2 x * norm2 y := by
  unfold norm2 dot rot
  simp only
  grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in

theorem normScale (x : P R) (a : R) : norm2 (scale a x) = a^2*norm2 x := by
  unfold norm2 dot scale
  simp only
  grind

theorem unitSixth {v : P R} (hv : 0 < norm2 v) : unit (sixth v) := by
  have hp := cubePos hv
  have h := congrArg (fun x => x^2) (divCancel 1 _ hp)
  unfold unit sixth
  simp only [normScale,normRot]
  grind

theorem labelAt {root : R → R} (hr : RealField R root) {n : Nat} (hn : 0 < n)
    {X : Config R} (hw : Wide X) {p z u : P R}
    (hu : labelWitness root n p X z u) : label root n p X z = u := by
  have h : ∃ v, labelWitness root n p X z v := ⟨u,hu⟩
  rw [label,dif_pos h]
  exact labelUnique hr hn hw (Classical.choose_spec h) hu

theorem labelRegular {root : R → R} (hr : RealField R root) {n : Nat} (hn : 0 < n)
    {X : Config R} (hw : Wide X) (p z : P R) :
    (label root n p X z = origin ∧ ¬∃ u, labelWitness root n p X z u) ∨
    (unit (label root n p X z) ∧
      ∃ a b c o, GoodTriple X a b c ∧ EmptyDisk X o a b c ∧
        OpenTri a b c (unscale root n p z) ∧ label root n p X z = sixth (csub b a)) := by
  by_cases h : ∃ u, labelWitness root n p X z u
  · obtain ⟨u,hu⟩ := h
    have he := labelAt hr hn hw hu
    obtain ⟨a,ha,b,hb,c,hc,_,_,ht,h1,h2,h3,ha',hb',hc',rfl⟩ := hu
    have hg : GoodTriple X a b c := ⟨ha,hb,hc,ht,h1,h2,h3⟩
    obtain ⟨o,ho⟩ := goodEmptyDisk hw hg
    exact Or.inr ⟨by rw [he]; exact unitSixth (squarePos b a (Ne.symm (leftNeq ht))),
      a,b,c,o,hg,ho,⟨pullLeft hr hn ha',pullLeft hr hn hb',pullLeft hr hn hc'⟩,he⟩
  exact Or.inl ⟨by rw [label,dif_neg h],h⟩

end
end PlanarLJ.Analysis
