import LJ.Sweep

/-! Strict noncrossing from the affine difference of the two disc tests. -/
namespace PlanarLJ.Analysis
open Std Lean.Grind Classical PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Existence PlanarLJ.Extraction
noncomputable section
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in

theorem compareDiscs (a b c d : P R) :
    Plane (fun p => sideTest a b p-sideTest c d p) := by
  refine ⟨c.1+d.1-a.1-b.1,c.2+d.2-a.2-b.2,dot a b-dot c d,?_⟩
  intro p
  unfold sideTest dot csub
  simp only
  grind

theorem noCross {X : Config R} {a b c d : P R} {t r : R}
    (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X) (hd : d ∈ X)
    (h : Out X t a b) (g : Out X t c d)
    (h1 : sx t a < sx t c) (h2 : sx t c < r) (h3 : r < sx t b) (h4 : r < sx t d) :
    rayY t a b r ≠ rayY t c d r := by
  intro hn
  have he : atRay t a b r = atRay t c d r := by unfold atRay; rw [hn]
  let f := fun p => sideTest a b p-sideTest c d p
  have hf : Plane f := compareDiscs _ _ _ _
  have z1 (x y : P R) : sideTest x y x = 0 := by unfold sideTest dot csub; simp only; grind
  have z2 (x y : P R) : sideTest x y y = 0 := by unfold sideTest dot csub; simp only; grind
  have fa : f a ≤ 0 := by unfold f; rw [z1]; have := diskNonnegative g.1 ha; grind
  have fb : f b ≤ 0 := by unfold f; rw [z2]; have := diskNonnegative g.1 hb; grind
  have fd : 0 ≤ f d := by unfold f; rw [z2 c d]; have := diskNonnegative h.1 hd; grind
  have fc : 0 < f c := by
    have hn1 : c ≠ a := by intro e; subst c; grind
    have hn2 : c ≠ b := by intro e; subst c; grind
    have := h.1.2.2 c hc hn1 hn2
    have := sideFormula a b c
    unfold f
    rw [z1 c d]
    grind
  have h5 : f (atRay t a b r) ≤ 0 := by
    apply posCancel (by grind : 0 < sx t b-sx t a)
    rw [rayPlane hf h.2]
    have := OrderedRing.mul_le_mul_of_nonneg_left fa (by grind : 0 ≤ sx t b-r)
    have := OrderedRing.mul_le_mul_of_nonneg_left fb (by grind : 0 ≤ r-sx t a)
    grind
  rw [he] at h5
  have ht := OrderedRing.mul_le_mul_of_nonneg_left h5 (by grind : 0 ≤ sx t d-sx t c)
  rw [rayPlane hf g.2] at ht
  have := OrderedRing.mul_pos (by grind : 0 < sx t d-r) fc
  have := OrderedRing.mul_nonneg (by grind : 0 ≤ r-sx t c) fd
  grind

theorem weightedInterior {s u v w : R} (hu : u < s) (hv : 0 < v) (hw : 0 < w) :
    ∃ r, u < r ∧ r < s ∧ (s-r)*v = (r-u)*w := by
  let r := (s*v+u*w)/(v+w)
  have hp : 0 < v+w := by grind
  have h : (v+w)*r = s*v+u*w := divCancel _ _ hp
  refine ⟨r,?_,?_,by grind⟩
  · apply Classical.byContradiction
    intro hn
    have := OrderedRing.mul_le_mul_of_nonneg_left (by grind : r ≤ u) (Preorder.le_of_lt hp)
    have := OrderedRing.mul_pos (by grind : 0 < s-u) hv
    grind
  apply Classical.byContradiction
  intro hn
  have := OrderedRing.mul_le_mul_of_nonneg_left (by grind : s ≤ r) (Preorder.le_of_lt hp)
  have := OrderedRing.mul_pos (by grind : 0 < s-u) hw
  grind

theorem cannotSwap {X : Config R} {a b c d : P R} {t s : R}
    (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X) (hd : d ∈ X)
    (h : Out X t a b) (g : Out X t c d)
    (h1 : sx t a < sx t c) (h2 : sx t c < s) (h3 : s ≤ sx t b) (h4 : s ≤ sx t d)
    (hswap : (rayY t a b (sx t c) < c.2 ∧ rayY t c d s < rayY t a b s) ∨
       (c.2 < rayY t a b (sx t c) ∧ rayY t a b s < rayY t c d s)) : False := by
  let p := c.2 - rayY t a b (sx t c)
  let q := rayY t a b s - rayY t c d s
  have hh : ∃ r, sx t c < r ∧ r < s ∧ (s-r)*p = (r-sx t c)*q := by
    rcases hswap with h'|h'
    · exact weightedInterior h2 (by unfold p; grind) (by unfold q; grind)
    obtain ⟨r,h5,h6,h7⟩ := weightedInterior h2 (by unfold p; grind : 0 < -p)
      (by unfold q; grind : 0 < -q)
    exact ⟨r,h5,h6,by grind⟩
  obtain ⟨r,h5,h6,h7⟩ := hh
  apply noCross ha hb hc hd h g h1 h5 (by grind) (by grind)
  have h8 := rayRelation a b t r s (sx t c)
  have h9 := rayRelation c d t r s (sx t c)
  rw [show rayY t c d (sx t c) = c.2 by unfold rayY; grind] at h9
  unfold p q at h7
  apply cancelEq (by grind : 0 < s-sx t c)
  grind

end
end PlanarLJ.Analysis
