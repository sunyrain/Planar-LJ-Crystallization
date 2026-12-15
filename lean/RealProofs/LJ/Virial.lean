import LJ.DistanceOptimum
/-! Exact dilation of a free ground state, with no first-variation hypothesis. -/
namespace PlanarLJ.Analysis
open Std Lean.Grind Classical PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Existence PlanarLJ.Extraction
noncomputable section
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]


omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem atUnitScale (Y : Config R) : scaledSites (1:R) Y = Y := by
  have h : scale (1:R) = id := by
    funext x
    apply Prod.ext <;> simp only [scale,id] <;> grind
  rw [scaledSites,h,List.map_id]

theorem finiteVirial {root : R → R} (hr : RealField R root)
    {B : Bulk R} (hb : B.correct) {F : Nat → R} {n : Nat} (hn : 2 ≤ n)
    (hm : minimum B n (F n)) {Y : Config R} (hy : admissible n Y)
    (he : energy B Y = F n) :
    alpha B * moment 2 Y = moment 1 Y ∧
    (alpha B)^2 * moment 2 Y = -F n ∧ alpha B * moment 1 Y = -F n := by
  have ht := energySquareIdentity hn hy B (by grind : (0:R)<1)
  have hk := maximizerFromGround hr hb hn hm hy he
  have hp : (0:R) < natR n := natPos (by omega)
  have hK : natR n * optimumK F n = -F n := divCancel _ _ hp
  have hA : alpha B / (1:R)^6 = alpha B := by
    have := divCancel (alpha B) ((1:R)^6) (by grind)
    grind
  rw [atUnitScale,he,hk,hK,hA] at ht
  have hpos := momentPositive hn hy 2
  let u := alpha B - moment 1 Y / moment 2 Y
  have hz : u = 0 := by
    apply Classical.byContradiction
    intro hu
    have hsq : 0 < u^2 := by
      by_cases hh : 0 < u
      · have := OrderedRing.mul_pos hh hh
        grind
      · have := OrderedRing.mul_pos (by grind : 0 < -u) (by grind : 0 < -u)
        grind
    have := OrderedRing.mul_pos hpos hsq
    unfold u at this
    grind
  have ha : alpha B = moment 1 Y / moment 2 Y := by unfold u at hz; grind
  have hmom : alpha B * moment 2 Y = moment 1 Y := by
    rw [ha]
    have := divCancel (moment 1 Y) _ hpos
    grind
  have hh := scaleEnergyFormula (by grind : (0:R)<1) B Y
  rw [atUnitScale,he,hA] at hh
  have hi := congrArg (fun x : R => alpha B*x) hmom
  exact ⟨hmom,by grind,by grind⟩

theorem groundDilation {root : R → R} (hr : RealField R root)
    {B : Bulk R} (hb : B.correct) {F : Nat → R} {n : Nat} (hn : 2 ≤ n)
    (hm : minimum B n (F n)) {Y : Config R} (hy : admissible n Y)
    (he : energy B Y = F n) {s : R} (hs : 0 < s) :
    energy B (scaledSites s Y) - F n = (-F n)*(1/s^6 - 1)^2 := by
  have ⟨_,h1,h2⟩ := finiteVirial hr hb hn hm hy he
  rw [scaleEnergyFormula hs,← divProd]
  have he1 := congrArg (fun x : R => x * (1/s^6)^2) h1
  have he2 := congrArg (fun x : R => x * (1/s^6)) h2
  grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem sixthChord (s : R) :
    (s-1)*(1+s+s^2+s^3+s^4+s^5) = s^6-1 := by grind

def stretch (root : R → R) (c : R) (n : Nat) := 1 + c/root (natR n)
def secant6 (s : R) := (1+s+s^2+s^3+s^4+s^5)*(1/s^6)

theorem stretchPos {root : R → R} (hr : RealField R root)
    {c : R} (hc : 0 < c) {n : Nat} (hn : 0 < n) : 0 < stretch root c n := by
  have h := positiveRatio hc (rootPos hr (natPos hn))
  unfold stretch
  grind

theorem scaledSecant {root : R → R} (hr : RealField R root)
    {c : R} (hc : 0 < c) {n : Nat} (hn : 0 < n) :
    root (natR n) * (1/(stretch root c n)^6 - 1) = -c * secant6 (stretch root c n) := by
  let s := stretch root c n
  have hs : 0 < s := stretchPos hr hc hn
  have h₁ : (s-1)*root (natR n) = c := by
    have := divCancel c _ (rootPos hr (natPos hn))
    unfold s stretch
    grind
  have h₂ : 0 < s^6 := by have := OrderedRing.mul_pos (cubePos hs) (cubePos hs); grind
  have h₃ : (s-1)*secant6 s = 1-1/s^6 := by
    have := congrArg (fun x : R => x*(1/s^6)) (sixthChord s)
    have h₄ := divCancel 1 _ h₂
    unfold secant6
    grind
  have h := congrArg (fun x : R => x*secant6 s) h₁
  have hh := congrArg (fun x : R => root (natR n)*x) h₃
  change root (natR n)*(1/s^6-1) = -c*secant6 s
  grind

theorem stretchCost {root : R → R} (hr : RealField R root)
    {B : Bulk R} (hb : B.correct) {F : Nat → R} {n : Nat} (hn : 2 ≤ n)
    (hm : minimum B n (F n)) {Y : Config R} (hy : admissible n Y)
    (he : energy B Y = F n) {c : R} (hc : 0 < c) :
    energy B (scaledSites (stretch root c n) Y) - F n =
      (-1)*(F n/natR n) * (c * secant6 (stretch root c n))^2 := by
  have hn' : 0 < n := by omega
  have hp : (0:R) < natR n := natPos hn'
  rw [groundDilation hr hb hn hm hy he (stretchPos hr hc hn')]
  let s := stretch root c n
  have h₁ := congrArg (fun x : R => x^2) (scaledSecant hr hc hn')
  have h₂ := congrArg (fun x : R => x*(1/s^6-1)^2) (hr.2.2.1 _ (Preorder.le_of_lt hp)).2
  have h₃ : (c*secant6 s)^2 = natR n*(1/s^6-1)^2 := by
    change (root (natR n)*(1/s^6 - 1))^2 = (-c*secant6 s)^2 at h₁
    grind
  change -F n*(1/s^6-1)^2 = -1*(F n/natR n)*(c*secant6 s)^2
  rw [h₃]
  have := congrArg (fun x : R => x*(1/s^6-1)^2) (divCancel (F n) _ hp)
  grind

end
end PlanarLJ.Analysis
