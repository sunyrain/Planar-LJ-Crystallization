import LJ.ScaleRoot
/-! In (G6a), the point set and energy are the original ones from LJ.Model.
The moments are half the off-diagonal double sums, with q=1,2 for I6,I12. -/
namespace PlanarLJ.Analysis
open Std Lean.Grind Classical PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Existence PlanarLJ.Extraction
noncomputable section
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]


def invSix (x y : P R) : R := if x = y then 0 else 1/(d2 x y)^3

def moment (q : Nat) (Y : Config R) : R :=
  (vsum Y fun x => vsum Y fun y => (invSix x y)^q) / 2

def quotientK (Y : Config R) : R :=
  (moment 1 Y)^2 / (natR Y.length * moment 2 Y)

def optimumK (F : Nat → R) (n : Nat) : R := -(F n) / natR n

def scaledSites (s : R) (Y : Config R) := Y.map (scale s)

def attainsK (n : Nat) (k : R) : Prop :=
  (∃ Y, admissible n Y ∧ quotientK Y = k) ∧
    ∀ Y, admissible n Y → quotientK Y ≤ k

theorem scaleInject {s : R} (hs : 0 < s) {x y : P R}
    (he : scale s x = scale s y) : x = y := by
  exact Prod.ext (cancelEq hs (congrArg Prod.fst he)) (cancelEq hs (congrArg Prod.snd he))

theorem scaleAdmissible {s : R} (hs : 0 < s) {n : Nat} {Y : Config R}
    (hy : admissible n Y) : admissible n (scaledSites s Y) := by
  refine ⟨?_,by simp only [scaledSites,List.length_map,hy.2]⟩
  unfold scaledSites List.Nodup
  rw [List.pairwise_map]
  apply List.Pairwise.imp _ hy.1
  intro x y h e
  exact h (scaleInject hs e)

theorem sumStrictWitness {I : Type} (L : List I) (f : I → R)
    (h : ∀ i, 0 ≤ f i) {i : I} (hi : i ∈ L) (hp : 0 < f i) : 0 < vsum L f := by
  induction L with
  | nil => simp at hi
  | cons x L ih =>
    have h₀ := sumCompare L (fun _ => (0:R)) f (fun j _ => h j)
    rw [sum_zero] at h₀
    have h₁ := h x
    change 0 < f x + vsum L f
    rcases List.mem_cons.mp hi with hj|hj
    · grind
    · have := ih hj
      grind

theorem powerNonneg (x y : P R) (q : Nat) : 0 ≤ (invSix x y)^q := by
  have h : 0 ≤ invSix x y := by
    unfold invSix
    split
    · grind
    · next h => exact Preorder.le_of_lt (positiveRatio (by grind) (cubePos (squarePos x y h)))
  induction q with
  | zero => grind
  | succ q ih =>
    rw [Semiring.pow_succ]
    exact OrderedRing.mul_nonneg ih h

theorem momentPositive {n : Nat} (hn : 2 ≤ n) {Y : Config R} (hy : admissible n Y)
    (q : Nat) : 0 < moment q Y := by
  obtain ⟨x,hx,y,hy',hne⟩ : ∃ x ∈ Y, ∃ y ∈ Y, x ≠ y := by
    obtain ⟨hnd,hlen⟩ := hy
    match Y with
    | [] => simp at hlen; omega
    | [_] => simp at hlen; omega
    | x::y::zs =>
      exact ⟨x,by simp,y,by simp,fun h =>
        (List.nodup_cons.mp hnd).1 (by simp [h])⟩
  have hypos : 0 < invSix x y := by
    rw [invSix,if_neg hne]
    exact positiveRatio (by grind) (cubePos (squarePos x y hne))
  have hq : 0 < (invSix x y)^q := by
    induction q with
    | zero => grind
    | succ q ih =>
      rw [Semiring.pow_succ]
      exact OrderedRing.mul_pos ih hypos
  apply positiveRatio _ (by grind : (0:R) < 2)
  apply sumStrictWitness Y _ _ hx
  · exact sumStrictWitness Y _ (fun i => powerNonneg x i q) hy' hq
  · intro i
    have hh := sumCompare Y (fun _ => (0:R)) (fun j => (invSix i j)^q)
      (fun j _ => powerNonneg i j q)
    rwa [sum_zero] at hh

theorem scalePairFormula {s : R} (hs : 0 < s) (B : Bulk R) (x y : P R) :
    pair B (scale s x) (scale s y) =
      (alpha B/s^6)^2 * (invSix x y)^2 - (2*(alpha B/s^6)) * (invSix x y)^1 := by
  by_cases h : x = y
  · subst y
    rw [pair,if_pos rfl,invSix,if_pos rfl]
    grind
  have h' : scale s x ≠ scale s y := fun he => h (scaleInject hs he)
  have hp := cubePos (squarePos x y h)
  have hs6 : 0 < s^6 := by have := OrderedRing.mul_pos (cubePos hs) (cubePos hs); grind
  have hd : d2 (scale s x) (scale s y) = s*s*d2 x y := by
    simp only [d2,norm2,dot,csub,scale]
    grind
  have hk : (d2 (scale s x) (scale s y))^3 = s^6 * (d2 x y)^3 := by rw [hd]; grind
  have ha : alpha B / (d2 (scale s x) (scale s y))^3 =
      (alpha B/s^6) * (1/(d2 x y)^3) := by
    rw [hk]
    apply cancelEq (OrderedRing.mul_pos hs6 hp)
    rw [divCancel _ _ (OrderedRing.mul_pos hs6 hp)]
    have he := congrArg (fun z : R => z * ((d2 x y)^3 * (1/(d2 x y)^3)))
      (divCancel (alpha B) _ hs6)
    have h2 := congrArg (fun z : R => (alpha B)*z) (divCancel 1 _ hp)
    grind
  rw [pair,if_neg h',lj,ha,invSix,if_neg h]
  grind

theorem scaleEnergyFormula {s : R} (hs : 0 < s) (B : Bulk R) (Y : Config R) :
    energy B (scaledSites s Y) =
      (alpha B/s^6)^2 * moment 2 Y - (2*(alpha B/s^6))*moment 1 Y := by
  simp only [energy,scaledSites,sumMap,scalePairFormula hs,sumSub,sum_mul,moment]
  grind

end
end PlanarLJ.Analysis
