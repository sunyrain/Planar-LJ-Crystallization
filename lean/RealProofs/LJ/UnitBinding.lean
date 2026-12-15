import LJ.ScaleRoot
import LJ.Atoms
/-! Appendix F.4. Finite split cost by aligning two supporting lines. -/
namespace PlanarLJ.Analysis
open Std Lean.Grind Classical PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Existence PlanarLJ.Extraction
noncomputable section
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]


omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem twoDimShift (B : Bulk R) (Y : Config R) (t : P R) :
    energy B (Y.map (plusP t)) = energy B Y := by
  have hp : ∀ x y, pair B (plusP t x) (plusP t y) = pair B x y := by
    intro x y
    have h1 : d2 (plusP t x) (plusP t y) = d2 x y := by
      simp only [plusP,d2,norm2,csub,dot]
      grind
    have h2 : plusP t x = plusP t y ↔ x = y :=
      ⟨plusInj t,fun he => congrArg _ he⟩
    simp only [pair,h1,h2]
  simp only [energy,sumMap,hp]

theorem ljOuterSign {a s t : R} (hs : 0 < s) (he : s^6 = a)
    (ht : s*s ≤ t) : lj a t ≤ 0 := by
  have hp := OrderedRing.mul_pos hs hs
  have ht' : 0 < t := by grind
  have h := cubeMono (Preorder.le_of_lt hp) ht
  have ha : 0 < a := by rw [← he]; have := cubePos hp; grind
  have hpos := ratioPositive ha ht'
  have hq : a/t^3 ≤ 1 := by
    apply posCancel (cubePos ht')
    rw [divCancel _ _ (cubePos ht')]
    grind
  have hh := OrderedRing.mul_nonneg (Preorder.le_of_lt hpos) (by grind : 0 ≤ 1 - a/t^3)
  rw [lj]
  grind

theorem ljContact {a s : R} (hs : 0 < s) (he : s^6 = a) : lj a (s*s) = -1 := by
  have hp := cubePos (OrderedRing.mul_pos hs hs)
  have h : a/(s*s)^3 = 1 := by
    apply cancelEq hp
    rw [divCancel _ _ hp]
    grind
  rw [lj,h]
  grind

theorem crossBoundMember {I : Type} (X : List I) (f : I → R)
    (h : ∀ x ∈ X, f x ≤ 0) {x : I} (hx : x ∈ X) : vsum X f ≤ f x := by
  obtain ⟨U,V,he⟩ := List.mem_iff_append.mp hx
  have hp : X.Perm (x :: (U++V)) := by rw [he]; exact List.perm_middle
  have hh := sumCompare (U++V) f (fun _ => 0) (fun z hz =>
    h z (hp.mem_iff.mpr (List.mem_cons_of_mem _ hz)))
  rw [sum_zero] at hh
  rw [vsumPerm hp]
  change f x + vsum (U++V) f ≤ f x
  grind

theorem alignedCoupling {B : Bulk R} {X Z : Config R}
    (h : ∀ x ∈ X, ∀ z ∈ Z, pair B x z ≤ 0)
    {x z : P R} (hx : x ∈ X) (hz : z ∈ Z) (hp : pair B x z = -1) :
    coupling B X Z ≤ -1 := by
  have hr : ∀ a ∈ X, vsum Z (pair B a) ≤ 0 := by
    intro a ha
    have ht := sumCompare Z (pair B a) (fun _ => 0) (h a ha)
    rwa [sum_zero] at ht
  rw [coupling,← hp]
  exact le_trans (crossBoundMember X _ hr hx) (crossBoundMember Z _ (h x hx) hz)

theorem nonemptySites {I : Type} {X : List I} (h : 0 < X.length) : ∃ x, x ∈ X := by
  cases X with
  | nil => simp at h
  | cons x xs => exact ⟨x,List.mem_cons_self⟩

theorem bindAtContact {root : R → R} (hr : RealField R root)
    {B : Bulk R} (hb : B.correct) {X Y : Config R} (hx : 0 < X.length) (hy : 0 < Y.length) :
    ∃ t : P R, (∀ x ∈ X, ∀ z ∈ Y.map (plusP t), x ≠ z) ∧
      coupling B X (Y.map (plusP t)) ≤ -1 := by
  obtain ⟨a,ha⟩ := nonemptySites hx
  obtain ⟨b,hb'⟩ := nonemptySites hy
  obtain ⟨p,hp,hp'⟩ := minMember X (fun w => -w.1) ha
  obtain ⟨q,hq,hq'⟩ := minMember Y (fun w => w.1) hb'
  obtain ⟨s,hs,he⟩ := positiveSixthRoot hr (alphaPositive B hb)
  let t : P R := (p.1+s-q.1,p.2-q.2)
  have hd : ∀ x ∈ X, ∀ z ∈ Y.map (plusP t), x ≠ z ∧ s*s ≤ d2 x z := by
    intro x h1 z h2
    obtain ⟨y,hy',rfl⟩ := List.mem_map.mp h2
    have h3 := hp' x h1
    have h4 := hq' y hy'
    have h5 : x.1+s ≤ (plusP t y).1 := by simp only [plusP,t]; grind
    have h6 := squareMono (Preorder.le_of_lt hs) (show s ≤ (plusP t y).1 - x.1 by grind)
    have h7 := OrderedRing.sq_nonneg (a := x.2-(plusP t y).2)
    refine ⟨fun e => ?_,?_⟩
    · rw [e] at h5
      grind
    · simp only [d2,norm2,csub,dot]
      grind
  have hz : plusP t q ∈ Y.map (plusP t) := List.mem_map_of_mem hq
  refine ⟨t,fun x h1 z h2 => (hd x h1 z h2).1,alignedCoupling ?_ hp hz ?_⟩
  · intro x h1 z h2
    rw [pair,if_neg (hd x h1 z h2).1]
    exact ljOuterSign hs he (hd x h1 z h2).2
  · have hh : d2 p (plusP t q) = s*s := by simp only [d2,norm2,csub,dot,plusP,t]; grind
    rw [pair,if_neg (hd _ hp _ hz).1,hh]
    exact ljContact hs he

theorem unitBinding {root : R → R} (hr : RealField R root) {B : Bulk R}
    (hb : B.correct) {F : Nat → R} (hm : ∀ n, minimum B n (F n))
    {i j : Nat} (hi : 0 < i) (hj : 0 < j) :
    F (i+j) + 1 ≤ F i + F j := by
  obtain ⟨X,⟨hx,lx⟩,he⟩ := (hm i).1
  obtain ⟨Y,⟨hy,ly⟩,he'⟩ := (hm j).1
  obtain ⟨t,h,hc⟩ := bindAtContact hr hb (X := X) (Y := Y) (by omega) (by omega)
  have had : admissible (i+j) (X ++ Y.map (plusP t)) :=
    ⟨List.nodup_append.mpr ⟨hx,plusNodup t hy,h⟩,
      by rw [List.length_append,List.length_map,lx,ly]⟩
  have hl := (hm _).2 _ had
  rw [appendEnergy,he,twoDimShift,he'] at hl
  grind

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem minimumOne {B : Bulk R} {v : R} (h : minimum B 1 v) : v = 0 := by
  obtain ⟨X,⟨_,hl⟩,he⟩ := h.1
  obtain ⟨x,hx⟩ := List.length_eq_one_iff.mp hl
  rw [hx] at he
  change (pair B x x + 0 + 0)/2 = v at he
  rw [pair,if_pos rfl] at he
  grind

theorem deletionAverage {B : Bulk R} {F : Nat → R} (hm : ∀ n, minimum B n (F n))
    {n : Nat} (hn : 0 < n) :
    natR n*(F (n-1) - F n) ≤ -(2*F n) := by
  obtain ⟨X,⟨hx,hl⟩,he⟩ := (hm n).1
  have hr : ∀ x ∈ X, vsum X (pair B x) ≤ F n - F (n-1) := by
    intro x h
    obtain ⟨Y,hp⟩ := permSite h
    have hy := (List.nodup_cons.mp (hp.nodup_iff.mp hx)).2
    have hly := hp.length_eq
    rw [List.length_cons] at hly
    have hh := (hm (n-1)).2 Y ⟨hy,by omega⟩
    have := deleteSite B hp
    grind
  have ht := sumCompare X (fun x => vsum X (pair B x)) (fun _ => F n - F (n-1)) hr
  rw [sumConst,hl] at ht
  unfold energy at he
  have := twiceHalf (vsum X fun x => vsum X (pair B x))
  grind

def leastSplit (F : Nat → R) (n : Nat) (d : R) : Prop :=
  (∃ k, 0 < k ∧ k < n ∧ d = F k + F (n-k) - F n) ∧
    ∀ k, 0 < k → k < n → d ≤ F k + F (n-k) - F n

theorem separationEnergy {root : R → R} (hr : RealField R root)
    {B : Bulk R} (hb : B.correct) {F : Nat → R} (hm : ∀ n, minimum B n (F n))
    {n : Nat} (hn : 2 ≤ n) :
    ∃ d, leastSplit F n d ∧ 1 ≤ d ∧ d ≤ F (n-1) - F n ∧
      F (n-1) - F n ≤ -(2*F n)/natR n ∧
      (sharpBulk B → -(2*F n)/natR n ≤ -2*eStar B) := by
  let f := fun j : Nat => F (j+1) + F (n-(j+1)) - F n
  obtain ⟨j,hj,hmin⟩ := minMember (List.range (n-1)) f
    (List.mem_range.mpr (by omega : 0 < n-1))
  have hj' := List.mem_range.mp hj
  have h : leastSplit F n (f j) := by
    refine ⟨⟨j+1,by omega,by omega,rfl⟩,?_⟩
    intro k hk hk'
    have hh := hmin (k-1) (List.mem_range.mpr (by omega))
    unfold f at hh ⊢
    rwa [show k-1+1 = k by omega] at hh
  have hu := unitBinding hr hb hm (by omega : 0 < j+1) (by omega : 0 < n-(j+1))
  rw [show j+1+(n-(j+1))=n by omega] at hu
  have hv := h.2 1 (by omega) (by omega)
  rw [minimumOne (hm 1)] at hv
  have hp : (0:R) < natR n := natPos (by omega)
  refine ⟨f j,h,by unfold f; grind,by grind,?_,?_⟩
  · apply posCancel hp
    rw [divCancel _ _ hp]
    exact deletionAverage hm (by omega)
  · intro hs
    apply posCancel hp
    rw [divCancel _ _ hp]
    have := (finiteSharpIff hm).mp hs n
    grind

end
end PlanarLJ.Analysis
