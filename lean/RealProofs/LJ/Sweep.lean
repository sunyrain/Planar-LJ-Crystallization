import LJ.Comparison

/-! A straight-line proof of sparsity. Use a generic horizontal
coordinate without changing the metric that defines the closed discs. -/
namespace PlanarLJ.Analysis
open Std Lean.Grind Classical PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Existence PlanarLJ.Extraction
noncomputable section
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

def sx (t : R) (a : P R) := a.1+t*a.2
def Generic (X : Config R) (t : R) : Prop :=
  ∀ a ∈ X, ∀ b ∈ X, sx t a = sx t b → a = b

theorem finiteCeil {I : Type} (X : List I) (f : I → R) : ∃ t, ∀ x ∈ X, f x < t := by
  induction X with
  | nil => exact ⟨0,by simp⟩
  | cons a as ih =>
    obtain ⟨t,hh⟩ := ih
    by_cases h : f a < t
    · refine ⟨t,?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl|hm
      · exact h
      exact hh _ hm
    refine ⟨f a+1,?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hm
    · grind
    have := hh _ hm
    grind

theorem genericExists (X : Config R) : ∃ t, Generic X t := by
  let f := fun a b : P R => (b.1-a.1)/(a.2-b.2)
  let g := fun a => Classical.choose (finiteCeil X (f a))
  have hg : ∀ a, ∀ b ∈ X, f a b < g a := fun a => Classical.choose_spec (finiteCeil X (f a))
  obtain ⟨t,ht⟩ := finiteCeil X g
  have aux : ∀ a ∈ X, ∀ b ∈ X, sx t a = sx t b → a.2 ≤ b.2 := by
    intro a ha b hb he
    apply Classical.byContradiction
    intro hn
    have hd : 0 < a.2-b.2 := by grind
    have hh : (a.2-b.2)*f a b = b.1-a.1 := divCancel _ _ hd
    have hl := hg a b hb
    have hu := ht a ha
    unfold sx at he
    have := OrderedRing.mul_lt_mul_of_pos_left (by grind : f a b < t) hd
    grind
  refine ⟨t,?_⟩
  intro a ha b hb he
  have h := aux a ha b hb he
  have h' := aux b hb a ha he.symm
  unfold sx at he
  exact Prod.ext (by grind) (by grind)

def slopeE (t : R) (a b : P R) := (b.2-a.2)/(sx t b-sx t a)
def rayY (t : R) (a b : P R) (r : R) := a.2+(r-sx t a)*slopeE t a b
def atRay (t : R) (a b : P R) (r : R) : P R :=
  (r-t*rayY t a b r,rayY t a b r)

def Out (X : Config R) (t : R) (a b : P R) : Prop :=
  Gabriel X a b ∧ sx t a < sx t b

theorem rayEnd {a b : P R} {t : R} (h : sx t a < sx t b) : rayY t a b (sx t b) = b.2 := by
  have hp : 0 < sx t b-sx t a := by grind
  have hh : (sx t b-sx t a)*slopeE t a b = b.2-a.2 := divCancel _ _ hp
  unfold rayY
  grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in

theorem rayFirst (t : R) (a b : P R) : atRay t a b (sx t a) = a := by
  unfold atRay rayY sx
  apply Prod.ext <;> simp only <;> grind

theorem rayLast {a b : P R} {t : R} (h : sx t a < sx t b) : atRay t a b (sx t b) = b := by
  rw [atRay,rayEnd h]
  unfold sx
  apply Prod.ext <;> simp only <;> grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in

theorem followsRay {a b p : P R} {t : R} (h : p.2 = rayY t a b (sx t p)) :
    p = atRay t a b (sx t p) := by
  rw [atRay,← h]
  unfold sx
  apply Prod.ext <;> simp only <;> grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in

theorem rayRelation (a b : P R) (t r s u : R) :
    (s-u)*rayY t a b r = (s-r)*rayY t a b u + (r-u)*rayY t a b s := by
  unfold rayY
  grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in

theorem onRayFormula {f : P R → R} (hf : Plane f) (a b : P R) (t r s u : R) :
    (s-u)*f (atRay t a b r) =
      (s-r)*f (atRay t a b u) + (r-u)*f (atRay t a b s) := by
  obtain ⟨p,q,w,h⟩ := hf
  have h1 := congrArg (fun z => p*t*z) (rayRelation a b t r s u)
  have h2 := congrArg (fun z => q*z) (rayRelation a b t r s u)
  rw [h,h,h]
  unfold atRay
  simp only
  grind

theorem rayPlane {f : P R → R} (hf : Plane f) {a b : P R} {t : R}
    (h : sx t a < sx t b) (r : R) :
    (sx t b-sx t a)*f (atRay t a b r) = (sx t b-r)*f a+(r-sx t a)*f b := by
  have he := onRayFormula hf a b t r (sx t b) (sx t a)
  rw [rayFirst,rayLast h] at he
  exact he

theorem diskNonnegative {X : Config R} {a b p : P R} (h : Gabriel X a b) (hp : p ∈ X) :
    0 ≤ sideTest a b p := by
  by_cases hn : p = a
  · subst p; unfold sideTest dot csub; simp only; grind
  by_cases hm : p = b
  · subst p; unfold sideTest dot csub; simp only; grind
  have := h.2.2 p hp hn hm
  have := sideFormula a b p
  grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in

theorem diameterInterp {t : R} {a b z : P R} (hb : b.2 = rayY t a b (sx t b))
    (hz : z.2 = rayY t a b (sx t z)) :
    (sx t z-sx t a)*sideTest a b z = (sx t z-sx t b)*d2 a z := by
  have hh := rayRelation a b t (sx t z) (sx t b) (sx t a)
  have h0 : rayY t a b (sx t a) = a.2 := by unfold rayY; grind
  rw [← hz,← hb,h0] at hh
  have x0 : (sx t z-sx t a)*(b.1-z.1) = (sx t z-sx t b)*(a.1-z.1) := by
    have hh' := congrArg (fun u => t*u) hh
    unfold sx at *
    grind
  have x1 := congrArg (fun u => (a.1-z.1)*u) x0
  have x2 := congrArg (fun u => (a.2-z.2)*u) hh
  unfold sideTest d2 norm2 dot csub
  simp only
  grind

theorem noMidSite {X : Config R} {a b z : P R} {t : R} (h : Out X t a b)
    (hz : z ∈ X) (h1 : sx t a < sx t z) (h2 : sx t z < sx t b)
    (hr : z.2 = rayY t a b (sx t z)) : False := by
  have hh := diameterInterp (rayEnd h.2).symm hr
  have hn : a ≠ z := by intro he; subst z; grind
  have hp := OrderedRing.mul_nonneg (by grind : 0 ≤ sx t z-sx t a) (diskNonnegative h.1 hz)
  have hq := OrderedRing.mul_pos (by grind : 0 < sx t b-sx t z) (squarePos a z hn)
  grind

theorem slopeUnique {X : Config R} {a b c : P R} {t : R} (hg : Generic X t)
    (hb : b ∈ X) (hc : c ∈ X) (ho : Out X t a b) (ho' : Out X t a c)
    (he : slopeE t a b = slopeE t a c) : b = c := by
  by_cases h1 : sx t b < sx t c
  · have h : rayY t a b (sx t b) = rayY t a c (sx t b) := by unfold rayY; rw [he]
    exact False.elim (noMidSite ho' hb ho.2 h1 ((rayEnd ho.2).symm.trans h))
  by_cases h2 : sx t c < sx t b
  · have h : rayY t a c (sx t c) = rayY t a b (sx t c) := by unfold rayY; rw [he]
    exact False.elim (noMidSite ho hc ho'.2 h2 ((rayEnd ho'.2).symm.trans h))
  exact hg b hb c hc (by grind)

end
end PlanarLJ.Analysis
