import LJ.Compression

/-!
A summable error for square and rectangular sections of the triangular
lattice. These estimates are used for finite blocks rather than ground states.
-/
namespace PlanarLJ.Grid
open Std Lean.Grind Classical PlanarLJ.Model PlanarLJ.Box PlanarLJ.Localization
noncomputable section
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

theorem fourthLower {t s : R} (ht : 1 ≤ t) (hs : t*t ≤ 2*s)
    {q : Nat} (hq : q = 3 ∨ q = 6) : t^4 ≤ 64 * s^q := by
  have hn : 0 ≤ t := by grind
  have h1 := OrderedRing.mul_le_mul_of_nonneg_right ht hn
  have h2 := cubeMono (OrderedRing.mul_nonneg hn hn) hs
  have h3 := cubeMono (by grind : (0:R) ≤ 1) (by grind : 1 ≤ 2*s)
  have h4 := OrderedRing.mul_le_mul_of_nonneg_right h3
    (Preorder.le_of_lt (cubePos (by grind : (0:R) < s)))
  have h5 := OrderedRing.mul_le_mul_of_nonneg_right
    (by grind : (1:R) ≤ t*t) (by have := OrderedRing.sq_nonneg (a := t^2); grind : 0 ≤ t^4)
  have h6 := cubePos (by grind : (0:R) < s)
  rcases hq with rfl|rfl <;> grind

theorem strongShell {b : R} (hb : 4*b*b = 3) {q : Nat} (hq : q = 3 ∨ q = 6)
    (k : Nat) (p : P R) (hp : p ∈ shell b k) :
    (natR (k+1):R)^4 * zterm q p ≤ 64 := by
  have hl := shellLower hb k p hp
  have h1 := fourthLower (geOne k) hl hq
  obtain ⟨hs,hpow,_⟩ := denominatorLower (geOne k) hl hq
  have hne : p ≠ origin := by
    rintro rfl
    change (0:R) < 0*0 + 0*0 at hs
    grind
  rw [zterm,if_neg hne]
  have hi := invPositive hpow
  have hh := OrderedRing.mul_le_mul_of_nonneg_right h1 (Preorder.le_of_lt hi)
  have hc := divCancel 1 _ hpow
  grind

def err (k : Nat) : R := 1536 / (natR (k+1) * natR (k+2))

theorem errPos (k : Nat) : 0 < (err k:R) := by
  have h := geOne (R := R) k
  have h' := geOne (R := R) (k+1)
  have ht := OrderedRing.mul_pos (by grind : 0 < (natR (k+1):R)) (by grind : 0 < (natR (k+2):R))
  have he := divCancel (1536:R) _ ht
  unfold err
  apply Classical.byContradiction
  intro hn
  have hh := OrderedRing.mul_le_mul_of_nonneg_left (by grind : (1536:R)/(natR (k+1)*natR (k+2)) ≤ 0)
    (Preorder.le_of_lt ht)
  grind

theorem errStep {t a : R} (ht : 1 ≤ t) (ha : 0 ≤ a) (h : t^4*a ≤ 64*(8*t)) :
    a ≤ 1536/(t*(t+1)) - 1536/((t+1)*(t+2)) := by
  have ht0 : 0 < t := by grind
  have ht1 : 0 < t+1 := by grind
  have ht2 : 0 < t+2 := by grind
  have ht3 := cubePos ht0
  have hu : t^3*a ≤ 512 := by apply posCancel ht0; grind
  have h1 := divCancel (1536:R) _ (OrderedRing.mul_pos ht0 ht1)
  have h2 := divCancel (1536:R) _ (OrderedRing.mul_pos ht1 ht2)
  have h3 := congrArg (fun z => z*(t+2)) h1
  have h4 := congrArg (fun z => t*z) h2
  have hb : t*(t+1)*(t+2) ≤ 6*t^3 := by
    have h5 := OrderedRing.mul_le_mul_of_nonneg_left
      (by grind : t+1 ≤ 2*t) (Preorder.le_of_lt (OrderedRing.mul_pos ht0 ht2))
    have h6 := OrderedRing.mul_le_mul_of_nonneg_left
      (by grind : t+2 ≤ 3*t) (Preorder.le_of_lt (OrderedRing.mul_pos ht0 ht0))
    grind
  have hm := OrderedRing.mul_le_mul_of_nonneg_right hb ha
  apply posCancel (OrderedRing.mul_pos (OrderedRing.mul_pos ht0 ht1) ht2)
  grind

theorem errTotal (m : Nat) : vsum (List.range m) (err (R := R)) ≤ 1536 := by
  have h : vsum (List.range m) (err (R := R)) + 1536/natR (m+1) = 1536 := by
    induction m with
    | zero =>
      have h1 : (natR 1:R) = 1 := by change (0:R)+1 = 1; grind
      have hi := divCancel 1536 (1:R) (by grind)
      change (0:R) + 1536/natR 1 = 1536
      grind
    | succ m ih =>
      rw [List.range_succ,appendSum]
      have ht := geOne (R := R) m
      have h1 : 0 < (natR (m+1):R) := by grind
      have h2 : 0 < (natR (m+2):R) := by rw [embedSucc]; grind
      have he : (err m:R) + 1536/natR (m+2) = 1536/natR (m+1) := by
        have ha := divCancel 1536 _ h1
        have hb := divCancel 1536 _ h2
        have hc := divCancel 1536 _ (OrderedRing.mul_pos h1 h2)
        have hd := congrArg (fun z => z * (natR (m+2):R)) ha
        have hh := congrArg (fun z => z * (natR (m+1):R)) hb
        have hm := embedSucc (R := R) (m+1)
        unfold err
        have hh' : (natR (m+1):R)*natR (m+2) ≠ 0 := by
          have := OrderedRing.mul_pos h1 h2
          grind
        have he' := Field.mul_inv_cancel hh'
        have hfac : ∀ x y : R, (natR (m+1):R)*natR (m+2)*x =
            natR (m+1)*natR (m+2)*y → x=y := by
          intro x y h
          have h' := congrArg (fun z => z * ((natR (m+1):R)*natR (m+2))⁻¹) h
          grind
        apply hfac
        grind
      have hh : vsum [m] (err (R := R)) = err m + 0 := rfl
      grind
  have ht := geOne (R := R) m
  have hp := divCancel 1536 (natR (m+1):R) (by grind)
  have hn : 0 ≤ 1536/(natR (m+1):R) := by
    apply posCancel (by grind : 0 < (natR (m+1):R))
    grind
  grind

theorem errBound {b : R} (hb : 4*b*b = 3) {q : Nat} (hq : q = 3 ∨ q = 6) (k : Nat) :
    Zsum b q (k+1) + err (k+1) ≤ Zsum b q k + err k := by
  have hx := positiveSum (shell b k) (zterm q) (by rw [shellLength]; omega)
    (fun p hp => (shellEstimate hb k p hp hq).1)
  have hu := sumUpperScaled (shell b k) (zterm q) (natR (k+1)^4)
    64 (fun p hp => strongShell hb hq k p hp)
  rw [shellLength,embedEight] at hu
  have ht := geOne (R := R) k
  have hs := errStep ht (Preorder.le_of_lt hx) hu
  have he : Zsum b q (k+1) = vsum (shell b k) (zterm q) + Zsum b q k := by
    unfold Zsum
    rw [latticeBox,appendSum]
  rw [he]
  unfold err
  rw [embedSucc (k+2),embedSucc (k+1)]
  have h' : (natR (k+1):R)+1+1 = natR (k+1)+2 := by grind
  rw [h']
  grind

theorem Zinterval {b z : R} (hb : 4*b*b = 3) {q : Nat} (hq : q = 3 ∨ q = 6)
    (hz : limit (Zsum b q) z) (k : Nat) :
    Zsum b q k ≤ z ∧ z ≤ Zsum b q k + err k := by
  have h : ∀ m, k ≤ m → Zsum b q k ≤ Zsum b q m ∧
      Zsum b q m + err m ≤ Zsum b q k + err k := by
    intro m hm
    induction m with
    | zero =>
      have e : k = 0 := by omega
      rw [e]
      exact ⟨le_refl _,le_refl _⟩
    | succ m ih =>
      by_cases e : k = m+1
      · rw [e]; exact ⟨le_refl _,le_refl _⟩
      · obtain ⟨h1,h2⟩ := ih (by omega)
        exact ⟨le_trans h1 (Preorder.le_of_lt (Zstep hb hq m).1),le_trans (errBound hb hq m) h2⟩
  constructor
  · apply Classical.byContradiction
    intro hn
    obtain ⟨N,hN⟩ := hz (Zsum b q k - z) (by grind)
    have hh := close_upper (hN (max k N) (Nat.le_max_right _ _))
    have hl := (h (max k N) (Nat.le_max_left _ _)).1
    grind
  · apply Classical.byContradiction
    intro hn
    obtain ⟨N,hN⟩ := hz (z - (Zsum b q k + err k)) (by grind)
    have hh := close_lower (hN (max k N) (Nat.le_max_right _ _))
    have hl := (h (max k N) (Nat.le_max_left _ _)).2
    have hp := errPos (R := R) (max k N)
    grind

def rect (f : R → R → R) (i j : Nat) := vsum (axis i) fun x => vsum (axis j) (f x)
def power (b : R) (q : Nat) (x y : R) := zterm q (latticePoint b x y)

theorem rectEq (b : R) (q n : Nat) : rect (power b q) n n = Zsum b q n := by
  induction n with
  | zero =>
    have he : latticePoint b 0 0 = origin := by
      apply Prod.ext
      · change (0:R) + 0/2 = 0
        rw [Field.div_eq_mul_inv]
        grind
      · change b*0 = 0
        grind
    change zterm q (latticePoint b 0 0) + 0 + 0 = zterm q origin + 0
    rw [he]
    grind
  | succ n ih =>
    have hrow : ∀ x : R, vsum (axis (n+1)) (power b q x) =
        power b q x (natR (n+1)) + (power b q x (-natR (n+1)) + vsum (axis n) (power b q x)) := by
      intro x
      rw [axis]
      rfl
    have houter : ∀ f : R → R, vsum (axis (n+1)) f =
        f (natR (n+1)) + (f (-natR (n+1)) + vsum (axis n) f) := by
      intro f
      rw [axis]
      rfl
    have he : Zsum b q (n+1) = vsum (shell b n) (zterm q) + Zsum b q n := by
      unfold Zsum
      rw [latticeBox,appendSum]
    rw [he,← ih,rect,houter,shell,appendSum,appendSum,appendSum]
    have ht : vsum (axis n) (fun x => vsum (axis (n+1)) (power b q x)) =
        vsum (axis n) (fun x => power b q x (natR (n+1))) +
        (vsum (axis n) (fun x => power b q x (-natR (n+1))) + rect (power b q) n n) := by
      simp only [hrow,sum_add,rect]
    rw [ht]
    simp only [sumMap]
    clear houter hrow ht
    have assoc : ∀ a b c d e : R, a+(b+(c+(d+e))) = (((a+b)+c)+d)+e := by
      intro a b c d e
      grind
    exact assoc _ _ _ _ _

theorem termNonneg (q : Nat) (p : P R) (hq : q = 3 ∨ q = 6) : 0 ≤ zterm q p := by
  unfold zterm
  split
  · exact le_refl _
  · rename_i he
    have h := squarePos p origin he
    have hh : d2 p origin = norm2 p := by
      unfold d2 norm2 dot csub origin
      simp only
      grind
    rw [hh] at h
    have hc := cubePos h
    have h6 := OrderedRing.mul_pos hc hc
    apply Preorder.le_of_lt
    apply invPositive
    rcases hq with rfl|rfl <;> grind

theorem axisMono (f : R → R) (h : ∀ x, 0 ≤ f x) {i j : Nat} (hij : i ≤ j) :
    vsum (axis i) f ≤ vsum (axis j) f := by
  induction j with
  | zero => have h0 : i = 0 := by omega
            rw [h0]; exact le_refl _
  | succ j ih =>
    by_cases e : i = j+1
    · rw [e]; exact le_refl _
    have hl := ih (by omega)
    have h1 := h (natR (j+1))
    have h2 := h (-natR (j+1))
    change vsum (axis i) f ≤ f (natR (j+1)) + (f (-natR (j+1)) + vsum (axis j) f)
    grind

theorem rectMono (b : R) {q : Nat} (hq : q = 3 ∨ q = 6) {i j k l : Nat} (hi : i ≤ k) (hj : j ≤ l) :
    rect (power b q) i j ≤ rect (power b q) k l := by
  have hp : ∀ x y, 0 ≤ power b q x y := fun _ _ => termNonneg _ _ hq
  have hr : ∀ x, 0 ≤ vsum (axis j) (power b q x) := by
    intro x
    have h := sumLower (power b q x) 0 (axis j) (fun y _ => hp x y)
    grind
  exact le_trans (axisMono _ hr hi)
    (sumCompare _ _ _ (fun x _ => axisMono (power b q x) (hp x) hj))

theorem rectInterval {b z : R} (hb : 4*b*b = 3) {q : Nat} (hq : q = 3 ∨ q = 6)
    (hz : limit (Zsum b q) z) (i j : Nat) :
    z-(err i+err j) ≤ rect (power b q) i j ∧ rect (power b q) i j ≤ z := by
  have hi := Zinterval hb hq hz i
  have hj := Zinterval hb hq hz j
  rw [← rectEq] at hi hj
  have hi' := errPos (R := R) i
  have hj' := errPos (R := R) j
  by_cases h : i ≤ j
  · have h1 := rectMono b hq (Nat.le_refl i) h
    have h2 := rectMono b hq h (Nat.le_refl j)
    grind
  · have h' : j ≤ i := by omega
    have h1 := rectMono b hq h' (Nat.le_refl j)
    have h2 := rectMono b hq (Nat.le_refl i) h'
    grind

end
end PlanarLJ.Grid
