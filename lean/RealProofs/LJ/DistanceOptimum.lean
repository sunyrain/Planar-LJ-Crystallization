import LJ.ScaleEnergy
/-! Equation (G6a). Finite equalities and the exact status of the limit. -/
namespace PlanarLJ.Analysis
open Std Lean.Grind Classical PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Existence PlanarLJ.Extraction
noncomputable section
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]


theorem squareAlways (u : R) : 0 ≤ u^2 := by
  by_cases h : 0 ≤ u
  · have := OrderedRing.mul_nonneg h h
    grind
  · have := OrderedRing.mul_nonneg (by grind : 0 ≤ -u) (by grind : 0 ≤ -u)
    grind

theorem completeScaleSquare {a b n : R} (hb : 0 < b) (hn : 0 < n) (t : R) :
    t^2*b - (2*t)*a = b*(t-a/b)^2 - n*(a^2/(n*b)) := by
  have h := divCancel a b hb
  have h1 := congrArg (fun x : R => t*x) h
  have h2 := congrArg (fun x : R => x^2) h
  have h3 := divCancel (a^2) (n*b) (OrderedRing.mul_pos hn hb)
  apply cancelEq hb
  have h4 := congrArg (fun x : R => b*x) h1
  grind

theorem energySquareIdentity {n : Nat} (hn : 2 ≤ n) {Y : Config R} (hy : admissible n Y)
    (B : Bulk R) {s : R} (hs : 0 < s) :
    energy B (scaledSites s Y) = moment 2 Y *
     (alpha B/s^6 - moment 1 Y / moment 2 Y)^2 - natR n * quotientK Y := by
  rw [scaleEnergyFormula hs,quotientK,hy.2]
  exact completeScaleSquare (momentPositive hn hy 2) (natPos (by omega)) _

theorem optimalScale {root : R → R} (hr : RealField R root)
    {B : Bulk R} (hb : B.correct) {n : Nat} (hn : 2 ≤ n) {Y : Config R}
    (hy : admissible n Y) :
    ∃ s : R, 0 < s ∧ s^6 = (alpha B * moment 2 Y)/moment 1 Y ∧
      admissible n (scaledSites s Y) ∧
      energy B (scaledSites s Y) = -(natR n * quotientK Y) ∧
      ∀ t : R, 0 < t → energy B (scaledSites s Y) ≤ energy B (scaledSites t Y) := by
  have h1 := momentPositive hn hy 1
  have h2 := momentPositive hn hy 2
  have hp := positiveRatio (OrderedRing.mul_pos (alphaPositive B hb) h2) h1
  obtain ⟨s,hs,he⟩ := positiveSixthRoot hr hp
  have hs6 : 0 < s^6 := by rw [he]; exact hp
  have heq : alpha B / s^6 = moment 1 Y / moment 2 Y := by
    apply cancelEq (OrderedRing.mul_pos hs6 h2)
    have ha := congrArg (fun x : R => moment 2 Y*x) (divCancel (alpha B) _ hs6)
    have hc := congrArg (fun x : R => s^6*x) (divCancel (moment 1 Y) _ h2)
    have hd := divCancel (alpha B*moment 2 Y) _ h1
    rw [← he] at hd
    grind
  have hE : energy B (scaledSites s Y) = -(natR n * quotientK Y) := by
    rw [energySquareIdentity hn hy B hs,heq]
    grind
  refine ⟨s,hs,he,scaleAdmissible hs hy,hE,?_⟩
  intro t ht
  rw [hE,energySquareIdentity hn hy B ht]
  have := OrderedRing.mul_nonneg (Preorder.le_of_lt h2)
    (squareAlways (alpha B/t^6 - moment 1 Y / moment 2 Y))
  grind

theorem unscaledLower {n : Nat} (hn : 2 ≤ n) {Y : Config R} (hy : admissible n Y)
    (B : Bulk R) :
    -(natR n * quotientK Y) ≤ energy B Y := by
  have hu : scaledSites (1:R) Y = Y := by
    have h : scale (1:R) = id := by
      funext x
      apply Prod.ext <;> simp only [scale,id] <;> grind
    rw [scaledSites,h,List.map_id]
  have hh := energySquareIdentity hn hy B (by grind : (0:R) < 1)
  rw [hu] at hh
  have h2 := momentPositive hn hy 2
  have := OrderedRing.mul_nonneg (Preorder.le_of_lt h2)
    (squareAlways (alpha B/(1:R)^6 - moment 1 Y / moment 2 Y))
  grind

theorem quotientBound {root : R → R} (hr : RealField R root)
    {B : Bulk R} (hb : B.correct) {F : Nat → R} {n : Nat} (hn : 2 ≤ n)
    (hm : minimum B n (F n)) {Y : Config R} (hy : admissible n Y) :
    quotientK Y ≤ optimumK F n := by
  obtain ⟨s,_,_,had,he,_⟩ := optimalScale hr hb hn hy
  have h := hm.2 _ had
  rw [he] at h
  have hp : (0:R) < natR n := natPos (by omega)
  apply posCancel hp
  rw [optimumK,divCancel _ _ hp]
  grind

theorem maximizerFromGround {root : R → R} (hr : RealField R root)
    {B : Bulk R} (hb : B.correct) {F : Nat → R} {n : Nat} (hn : 2 ≤ n)
    (hm : minimum B n (F n)) {Y : Config R} (hy : admissible n Y)
    (he : energy B Y = F n) : quotientK Y = optimumK F n := by
  have h₁ := quotientBound hr hb hn hm hy
  have h₂ := unscaledLower hn hy B
  have hp : (0:R) < natR n := natPos (by omega)
  have h₃ : optimumK F n ≤ quotientK Y := by
    apply posCancel hp
    rw [optimumK,divCancel _ _ hp]
    grind
  grind

theorem optimumAttained {root : R → R} (hr : RealField R root)
    {B : Bulk R} (hb : B.correct) {F : Nat → R} {n : Nat} (hn : 2 ≤ n)
    (hm : minimum B n (F n)) : attainsK n (optimumK F n) := by
  obtain ⟨Y,hy,he⟩ := hm.1
  exact ⟨⟨Y,hy,maximizerFromGround hr hb hn hm hy he⟩,
    fun _ ht => quotientBound hr hb hn hm ht⟩

theorem g6aIdentity {root : R → R} (hr : RealField R root)
    {F : Nat → R} {n : Nat} (hn : 0 < n) {k v : R} (hv : v = -(natR n * k)) :
    (v - F n) / root (natR n) = root (natR n) * (optimumK F n - k) := by
  have hp : (0:R) < natR n := natPos hn
  have hs := rootPos hr hp
  have he := (hr.2.2.1 _ (Preorder.le_of_lt hp)).2
  apply cancelEq hs
  rw [divCancel _ _ hs, optimumK]
  have h := divCancel (-F n) _ hp
  have hh := congrArg (fun x : R => x*((-F n)/natR n - k)) he
  grind

theorem g6aFinite {root : R → R} (hr : RealField R root)
    {B : Bulk R} (hb : B.correct) :
    ∃ F, (∀ n, minimum B n (F n)) ∧ ∀ n, 2 ≤ n →
      attainsK n (optimumK F n) ∧
      ∀ Y, admissible n Y → ∃ s : R, 0 < s ∧
        s^6 = (alpha B * moment 2 Y)/moment 1 Y ∧ admissible n (scaledSites s Y) ∧
        (energy B (scaledSites s Y) - F n) / root (natR n) =
          root (natR n) * (optimumK F n - quotientK Y) ∧
        (energy B (scaledSites s Y) = F n ↔ quotientK Y = optimumK F n) := by
  obtain ⟨F,hm⟩ := minimumSequence hr hb
  refine ⟨F,hm,?_⟩
  intro n hn
  refine ⟨optimumAttained hr hb hn (hm n),?_⟩
  intro Y hy
  obtain ⟨s,hs,hpow,hx,he,_⟩ := optimalScale hr hb hn hy
  refine ⟨s,hs,hpow,hx,g6aIdentity hr (by omega) he,?_⟩
  have hp : (0:R) < natR n := natPos (by omega)
  have hh : natR n * optimumK F n = -F n := divCancel _ _ hp
  constructor
  · intro h
    apply cancelEq hp
    grind
  · intro h
    rw [h,hh] at he
    grind

theorem scaledKMargins {root : R → R} (hr : RealField R root) (B : Bulk R)
    (F : Nat → R) {n : Nat} (hn : 0 < n) :
    root (natR n) * (-eStar B - optimumK F n) =
      (F n - natR n * eStar B) / root (natR n) := by
  have hp : (0:R) < natR n := natPos hn
  have hs := rootPos hr hp
  have he := (hr.2.2.1 _ (Preorder.le_of_lt hp)).2
  apply cancelEq hs
  rw [divCancel _ _ hs]
  have h : natR n * optimumK F n = -F n := divCancel _ _ hp
  have hh := congrArg (fun x : R => x*(-eStar B - optimumK F n)) he
  grind

theorem g6aLimitIff {root : R → R} (hr : RealField R root)
    (B : Bulk R) (F : Nat → R) (S : Surface R) :
    limit (fun n => root (natR n) * (-eStar B - optimumK F n))
      (2*root (S.A * B.b)) ↔ expansion B root S F := by
  constructor
  · intro h d hd
    obtain ⟨N,hN⟩ := h d hd
    refine ⟨N+1,?_⟩
    intro n hn
    dsimp only
    rw [← scaledKMargins hr B F (by omega : 0 < n)]
    exact hN n (by omega)
  · intro h d hd
    obtain ⟨N,hN⟩ := h d hd
    refine ⟨N+1,?_⟩
    intro n hn
    dsimp only
    rw [scaledKMargins hr B F (by omega : 0 < n)]
    exact hN n (by omega)

end
end PlanarLJ.Analysis
