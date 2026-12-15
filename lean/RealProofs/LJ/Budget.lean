import LJ.TrialPair
/-! Summability and angular averaging of the direct finite-shift error. -/
namespace PlanarLJ.Analysis
open Std Lean.Grind Classical PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Existence PlanarLJ.Extraction
noncomputable section
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]


def trialCoeff (n x : R) :=
  if 0 < x then if n = 1 then firstError x else (13*(1/n^3))/4 else 0
def budgetTerm (ν p : P R) := trialCoeff (norm2 p) (dot p ν)

theorem budgetDom {B : Bulk R} (hb : B.correct) {ν : P R} (hu : unit ν) :
    dominatesZ B.b (budgetTerm ν) 44 := by
  refine ⟨by grind,?_⟩
  intro p _
  have hz := termNonneg 3 p (Or.inl rfl)
  rw [budgetTerm,trialCoeff]
  split
  · next hx =>
    split
    · next hn =>
      rw [(unitZ hn).1]
      have h := (orbitLengths (projectedOrbit hb.2.1 p hu)).1
      have ht := firstErrorBounds (Preorder.le_of_lt hx)
        (rootCompare (by grind) (show dot p ν*dot p ν ≤ 1*1 by grind))
      grind
    · have hn : p ≠ origin := by
        intro he
        rw [he,dotOrigin] at hx
        grind
      rw [zterm,if_neg hn] at hz ⊢
      have := divCancel (13*(1/(norm2 p)^3)) 4 (by grind)
      grind
  · grind

theorem coeffOpposite (x : R) :
    trialCoeff 1 x + trialCoeff 1 (-x) = firstError (modR x) := by
  by_cases h : x < 0
  · rw [modR,if_pos h]
    simp only [trialCoeff,if_pos (show 0 < -x by grind),if_neg (show ¬0 < x by grind),
      if_true]
    grind
  · by_cases h' : 0 < x
    · rw [modR,if_neg h]
      simp only [trialCoeff,if_pos h',if_neg (show ¬0 < -x by grind),if_true]
      grind
    · rw [show x=0 by grind]
      unfold modR trialCoeff firstError
      grind

theorem farOpposite {n : R} (hn : 2 ≤ n) (x : R) :
    4*(trialCoeff n x + trialCoeff n (-x)) ≤ 13*(1/n^3) := by
  have hh := positiveRatio (by grind : (0:R)<1) (cubePos (by grind : 0 < n))
  have hc := divCancel (13*(1/n^3)) 4 (by grind)
  simp only [trialCoeff,if_neg (show n≠1 by grind)]
  split <;> split <;> grind

theorem firstCycleCap {x y : R} (h : orbitEq x y 1) :
    firstError (modR x)+firstError (modR y)+firstError (modR (y-x)) ≤ 57 := by
  obtain ⟨h1,h2,_,h3⟩ := firstShellMoments h
  have e : ∀ t : R, 1000*firstError t = 43300*t^3+140*t^2+t :=
    fun t => divCancel _ _ (by grind)
  have := e (modR x)
  have := e (modR y)
  have := e (modR (y-x))
  grind

theorem cycleBudgetCap {B : Bulk R} (hb : B.correct) {ν : P R} (hu : unit ν)
    {p : P R} (hp : Lattice B.b p) :
    cycleSum B.b (budgetTerm ν) p ≤ 12*zterm 3 p + 45*zterm 6 p := by
  have h1 : norm2 (spin B.b p) = norm2 p := spinDot hb.2.1 p p
  have h2 : dot (csub (spin B.b p) p) ν = dot (spin B.b p) ν - dot p ν := by
    simp only [dot,csub]; grind
  simp only [cycleSum,budgetTerm,oppDot,oppNorm,normThird hb.2.1,h1,h2]
  by_cases he : p = origin
  · have h0 : spin B.b p = origin := by
      rw [he]; apply Prod.ext <;> simp only [spin,origin] <;> grind
    rw [h0,he,dotOrigin,normOrigin,zterm,zterm]
    unfold trialCoeff
    grind
  rcases firstOrLarger hb.2.1 hp he with hn|hn
  · have h3 := projectedOrbit hb.2.1 p hu
    rw [hn] at h3
    rw [hn,(unitZ hn).1,(unitZ hn).2]
    have h4 := firstCycleCap h3
    have h5 := coeffOpposite (dot p ν)
    have h6 := coeffOpposite (dot (spin B.b p) ν)
    have h7 := coeffOpposite (dot (spin B.b p) ν - dot p ν)
    grind
  · have h3 := termNonneg 6 p (Or.inr rfl)
    have h4 := termNonneg 3 p (Or.inl rfl)
    have h5 := farOpposite hn (dot p ν)
    have h6 := farOpposite hn (dot (spin B.b p) ν)
    have h7 := farOpposite hn (dot (spin B.b p) ν - dot p ν)
    rw [zterm,if_neg he] at h4 ⊢
    grind

theorem totalBudget {root : R → R} (hr : RealField R root)
    {B : Bulk R} (hb : B.correct) {ν : P R} (hu : unit ν) :
    ∃ v, limit (boxSum B.b (budgetTerm ν)) v ∧ v < 58 := by
  have hd := budgetDom hb hu
  obtain ⟨v,hv⟩ := latticeSumExists hr hb hd
  have h := cycleLimit hr hb hd hv
  have h3 : limit (boxSum B.b (zterm 3)) B.z6 := hb.2.2.2.2.1
  have h6 : limit (boxSum B.b (zterm 6)) B.z12 := hb.2.2.2.2.2
  have hbound := boxAdd (boxTimes h3 12) (boxTimes h6 45)
  have hh := boxOrder h hbound (fun _ hp => cycleBudgetCap hb hu hp)
  have ⟨_,hz,_,hz'⟩ := detailedZIntervals hb
  exact ⟨v,hv,by grind⟩

end
end PlanarLJ.Analysis
