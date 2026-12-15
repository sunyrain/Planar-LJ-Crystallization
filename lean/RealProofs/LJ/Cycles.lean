import LJ.Series
/-! Sixfold averaging for absolutely summable functions, with a direct
nonnegative domination test. A controlled signed term can be shifted
by a multiple of the inverse-sixth-power summand before using this lemma. -/
namespace PlanarLJ.Analysis
open Std Lean.Grind Classical PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Existence PlanarLJ.Extraction
noncomputable section
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

open PlanarLJ.Compact

def cycleSum (b : R) (f : P R → R) (p : P R) :=
  let q := spin b p
  let z := csub q p
  f p + f q + f z + f (opp p) + f (opp q) + f (opp z)

theorem spinSecond {b : R} (hb : 4*b*b=3) (p : P R) :
    spin b (spin b p) = csub (spin b p) p := by
  have h1 := congrArg (fun t => t*p.1) hb
  have h2 := congrArg (fun t => t*p.2) hb
  apply Prod.ext <;> simp only [spin,csub] <;> grind

theorem boxAdd {b : R} {f g : P R → R} {u v : R} (hf : limit (boxSum b f) u)
    (hg : limit (boxSum b g) v) :
    limit (boxSum b (fun p => f p + g p)) (u+v) := by
  have h := nearLimitEquiv.mp (Compact.add (nearLimitEquiv.mpr hf) (nearLimitEquiv.mpr hg))
  unfold boxSum at *
  simp only [sum_add]
  exact h

theorem boxTimes {b : R} {f : P R → R} {u : R} (hf : limit (boxSum b f) u)
    (a : R) : limit (boxSum b (fun p => a*f p)) (a*u) := by
  have h := nearLimitEquiv.mp (Compact.mul (fixed (a := a)) (nearLimitEquiv.mpr hf))
  unfold boxSum at *
  simp only [sum_mul]
  exact h

theorem boxSub {b : R} {f g : P R → R} {u v : R} (hf : limit (boxSum b f) u)
    (hg : limit (boxSum b g) v) :
    limit (boxSum b (fun p => f p - g p)) (u-v) := by
  have h := nearLimitEquiv.mp (Compact.sub (nearLimitEquiv.mpr hf) (nearLimitEquiv.mpr hg))
  unfold boxSum at *
  simp only [sumSub]
  exact h

theorem boxOrder {b : R} {f g : P R → R} {u v : R} (hf : limit (boxSum b f) u)
    (hg : limit (boxSum b g) v) (h : ∀ p, Lattice b p → f p ≤ g p) : u ≤ v :=
  limitOrder hf hg (fun k => sumCompare _ _ _ (fun p hp => h _ (boxLattice b k p hp)))

theorem cycleLimit {root : R → R} (hr : RealField R root) {B : Bulk R} (hb : B.correct)
    {f : P R → R} {c u : R} (h : dominatesZ B.b f c) (hu : limit (boxSum B.b f) u) :
    limit (boxSum B.b (cycleSum B.b f)) (6*u) := by
  have h1 := rotateDomination hb.2.1 h
  have h2 := rotateDomination hb.2.1 h1
  have h3 := rotateDomination hb.2.1 h2
  have h4 := rotateDomination hb.2.1 h3
  have u1 := spunSumLimit hr hb h hu
  have u2 := spunSumLimit hr hb h1 u1
  have u3 := spunSumLimit hr hb h2 u2
  have u4 := spunSumLimit hr hb h3 u3
  have u5 := spunSumLimit hr hb h4 u4
  have ht := boxAdd (boxAdd (boxAdd (boxAdd (boxAdd hu u1) u2) u3) u4) u5
  simp only [spinThree hb.2.1] at ht
  simp only [spinSecond hb.2.1] at ht
  have hneg : ∀ p : P R, spin B.b (opp p) = opp (spin B.b p) := by
    intro p
    apply Prod.ext <;> simp only [opp,spin] <;> grind
  have hsub : ∀ p q : P R, csub (opp p) (opp q) = opp (csub p q) := by
    intro p q
    apply Prod.ext <;> simp only [opp,csub] <;> grind
  simp only [hneg,hsub] at ht
  rw [show 6*u = u+u+u+u+u+u by grind]
  exact ht

end
end PlanarLJ.Analysis
