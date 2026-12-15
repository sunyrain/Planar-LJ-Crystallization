import LJ.Projection

/-! Uniform separating projections, proved directly from the defining
half-planes. In particular, an atom need not stay in a fixed bounded
set for the argument to apply. -/
namespace PlanarLJ.Analysis
open Std Lean.Grind Classical PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Existence PlanarLJ.Extraction
noncomputable section
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

def NearSet (K : P R → Prop) (x : P R) (d : R) : Prop :=
  ∃ y, K y ∧ d2 x y < d*d

def Separates (K : P R → Prop) (d r : R) : Prop :=
  ∀ x, ¬ NearSet K x d →
    ∃ v t, unit v ∧ (∀ y, K y → dot y v ≤ t) ∧ t+2*r < dot x v

theorem contractNear {K : P R → Prop} {L d q : R} (hd : 0 < d) (hl : 0 < L)
    (hL : ∀ y, K y → norm2 y ≤ L)
    (hq : 8*(q*q)*(L+d*d) ≤ d*d) {x : P R} (hx : K (scale (1-q) x)) :
    NearSet K x d := by
  have hp := OrderedRing.mul_pos hd hd
  have h1 := hL _ hx
  rw [normScale] at h1
  have h2 := OrderedRing.sq_nonneg (a := q)
  have h3 := OrderedRing.mul_nonneg (by grind : 0 ≤ q*q) (Preorder.le_of_lt hl)
  have h4 : 8*(q*q) ≤ 1 := by apply posCancel hp; grind
  have h5 : 1 ≤ 4*(1-q)^2 := by
    have := OrderedRing.sq_nonneg (a := 2*q-1)
    grind
  have h6 : 0 ≤ norm2 x := by
    have := OrderedRing.sq_nonneg (a := x.1)
    have := OrderedRing.sq_nonneg (a := x.2)
    unfold norm2 dot
    grind
  have h7 := OrderedRing.mul_le_mul_of_nonneg_right h5 h6
  have h8 := OrderedRing.mul_le_mul_of_nonneg_left (by grind : norm2 x ≤ 4*L) h2
  have h9 := OrderedRing.mul_nonneg (by grind : 0 ≤ q*q) (Preorder.le_of_lt hp)
  refine ⟨_,hx,?_⟩
  have he : d2 x (scale (1-q) x) = q*q*norm2 x := by
    unfold d2 norm2 dot scale csub
    simp only
    grind
  rw [he]
  grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in

theorem dotSim {u : P R} (hu : unit u) (t : R) (x y : P R) :
    dot (scale t (rot u x)) (rot u y) = t*dot x y := by
  have h := congrArg (fun a => a*t*dot x y) (show norm2 u = 1 from hu)
  unfold norm2 dot rot scale at *
  simp only at *
  grind

theorem crystalBuffer {B : Bulk R} {root : R → R} {S : Surface R} {u : P R}
    (hr : RealField R root) (hb : B.correct) (hs : S.correct B root)
    (hi : InteriorBound S.c) (hu : unit u) {d : R} (hd : 0 < d) :
    ∃ r : R, 0 < r ∧ Separates (crystal B root S.c S.A u) d r := by
  obtain ⟨_,L,_,hl,hL,_⟩ := coreBody hr hb hs hi hu
  have hd' := OrderedRing.mul_pos hd hd
  obtain ⟨q,hq,hq',hsmall⟩ := smallFraction hd (by grind : 0 < L+d*d)
  obtain ⟨a,ha,hc⟩ := hi
  let t := root (B.b/S.A)
  have ht : 0 < t := by
    apply rootPos hr
    have h0 := hs.2.1
    have h1 := hb.1
    have h2 := divCancel B.b _ h0
    apply Classical.byContradiction
    intro hn
    have := OrderedRing.mul_le_mul_of_nonneg_left (by grind : B.b/S.A ≤ 0) (Preorder.le_of_lt h0)
    grind
  have hqa := OrderedRing.mul_pos hq ha
  refine ⟨t*(q*a),OrderedRing.mul_pos ht hqa,?_⟩
  intro x hx
  let z := undo t u x
  have he : scale t (rot u z) = x := (inverseSim ht hu x).1
  have hfail : ¬wulff S.c (scale (1-q) z) := by
    intro hw
    apply hx
    apply contractNear hd hl hL hsmall
    refine ⟨_,hw,?_⟩
    change scale (1-q) x = scale t (rot u (scale (1-q) z))
    rw [← he]
    unfold scale rot
    apply Prod.ext <;> simp only <;> grind
  have hex : ∃ v, unit v ∧ S.c v < dot (scale (1-q) z) v := by
    apply Classical.byContradiction
    intro hn
    apply hfail
    intro v hv
    have hh : ¬S.c v < dot (scale (1-q) z) v := fun h => hn ⟨v,hv,h⟩
    grind
  obtain ⟨v,hv,hv'⟩ := hex
  refine ⟨rot u v,t*S.c v,?_,?_,?_⟩
  · unfold unit at hu hv ⊢
    rw [normRot,hu,hv]
    grind
  · rintro _ ⟨w,hw,rfl⟩
    change dot (scale t (rot u w)) (rot u v) ≤ _
    rw [dotSim hu]
    exact OrderedRing.mul_le_mul_of_nonneg_left (hw _ hv) (Preorder.le_of_lt ht)
  · rw [← he,dotSim hu]
    have h1 := hc v hv
    have h2 : (1-q)*dot z v = dot (scale (1-q) z) v := by
      unfold scale dot
      simp only
      grind
    have h3 : S.c v + 2*(q*a) < dot z v := by
      apply Classical.byContradiction
      intro hn
      have h4 := OrderedRing.mul_le_mul_of_nonneg_left
        (by grind : dot z v ≤ S.c v + 2*(q*a)) (by grind : 0 ≤ 1-q)
      have h5 := OrderedRing.mul_le_mul_of_nonneg_left h1 (Preorder.le_of_lt hq)
      have h6 := OrderedRing.mul_pos hq hqa
      grind
    have := OrderedRing.mul_lt_mul_of_pos_left h3 ht
    grind

theorem supportDistance {K : P R → Prop} {r : R} (hr : 0 < r) {v : P R}
    (hv : unit v) {a : R} (ha : ∀ y, K y → dot y v ≤ a) {x : P R}
    (h : a+r < dot x v) : ¬NearSet K x r := by
  rintro ⟨z,hz,hd⟩
  have := ha z hz
  have := (projections (frame hv) (Preorder.le_of_lt hr) (Preorder.le_of_lt hd)).1
  grind

end
end PlanarLJ.Analysis
