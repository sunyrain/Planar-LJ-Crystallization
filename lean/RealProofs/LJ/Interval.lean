import LJ.Tension

/-! One-dimensional interval counts with mesh 1/k on [-k,k).
Both endpoint conventions are treated explicitly. -/
namespace PlanarLJ.Analysis
open Std Lean.Grind Classical PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Existence PlanarLJ.Extraction
noncomputable section
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

def ind (p : Prop) : R := if p then 1 else 0

def absc (k i : Nat) : R := natR i / (natR k:R) - natR k

def pts (k : Nat) : List R := (List.range (2*k*k)).map (absc k)

def avg (k : Nat) (f : R → R) : R := vsum (pts k) f / natR k

def interval (p : R → Prop) : Prop :=
  ∀ a b x, p a → p b → a ≤ x → x ≤ b → p x

theorem indMono {p q : Prop} (h : p → q) : (ind p:R) ≤ ind q := by
  unfold ind
  split <;> split <;> grind

theorem countCut (n : Nat) (p : Nat → Prop) (y : R) (hy : 0 ≤ y)
    (lo : ∀ i, natR i < y → p i) (hi : ∀ i, p i → natR i ≤ y) :
    let u := vsum (List.range n) (fun i => (ind (p i):R))
    u ≤ y+1 ∧ (y ≤ natR n → y ≤ u) ∧ (natR n ≤ y → u = natR n) := by
  induction n with
  | zero =>
    change (0:R) ≤ y+1 ∧ (y ≤ 0 → y ≤ 0) ∧ (0 ≤ y → (0:R) = 0)
    grind
  | succ n ih =>
    dsimp only at ih ⊢
    rw [addLast,embedSucc]
    by_cases h : p n
    · have := hi _ h
      rw [ind,if_pos h]
      grind
    · have hh : ¬ natR n < y := fun h' => h (lo n h')
      have := ih.2.1 (by grind)
      rw [ind,if_neg h]
      grind

theorem abscEq {k : Nat} (hk : 0 < k) (i : Nat) :
    (natR k:R)*absc k i = natR i - natR k*natR k := by
  have := divCancel (natR i) _ (natPos (R := R) hk)
  unfold absc
  grind

theorem cutAvg {k : Nat} (hk : 0 < k) {t : R} (ht : -natR k ≤ t) (ht' : t ≤ natR k)
    (p : R → Prop) (lo : ∀ x, x < t → p x) (hi : ∀ x, p x → x ≤ t)
    {d : R} (hd : 1 ≤ natR k*d) :
    t+natR k ≤ avg k (fun x => ind (p x)) ∧ avg k (fun x => ind (p x)) ≤ t+natR k+d := by
  have hp := natPos (R := R) hk
  let y := (natR k:R)*(t+natR k)
  have hy := OrderedRing.mul_nonneg (Preorder.le_of_lt hp) (by grind : 0 ≤ t+natR k)
  have hn : y ≤ natR (2*k*k) := by
    have h2 : (natR 2:R) = 2 := by change (0:R)+1+1 = 2; grind
    rw [natMul,natMul,h2]
    have := OrderedRing.mul_le_mul_of_nonneg_left ht' (Preorder.le_of_lt hp)
    unfold y
    grind
  have h1 : ∀ i : Nat, natR i < y → p (absc k i) := by
    intro i h
    apply lo
    have he := abscEq (R := R) hk i
    apply Classical.byContradiction
    intro hn'
    have := OrderedRing.mul_le_mul_of_nonneg_left (by grind : t ≤ absc k i) (Preorder.le_of_lt hp)
    unfold y at h
    grind
  have h2 : ∀ i : Nat, p (absc k i) → natR i ≤ y := by
    intro i h
    have := OrderedRing.mul_le_mul_of_nonneg_left (hi _ h) (Preorder.le_of_lt hp)
    have he := abscEq (R := R) hk i
    unfold y
    grind
  have h := countCut (2*k*k) (fun i => p (absc k i)) y hy h1 h2
  have ha := h.1
  have hb := h.2.1 hn
  unfold avg pts
  rw [sumMap]
  constructor <;> apply posCancel hp <;> rw [divCancel _ _ hp] <;> unfold y at ha hb <;> grind

theorem avgScale {k : Nat} (hk : 0 < k) (f : R → R) :
    (natR k:R)*avg k f = vsum (pts k) f := divCancel _ _ (natPos hk)

theorem avgMono {k : Nat} (hk : 0 < k) {f g : R → R} (h : ∀ x ∈ pts k, f x ≤ g x) :
    avg k f ≤ avg k g := by
  apply posCancel (natPos hk)
  rw [avgScale hk,avgScale hk]
  exact sumCompare _ _ _ h

theorem avgZero {k : Nat} (hk : 0 < k) : avg k (fun _ => (0:R)) = 0 := by
  have h := avgScale hk (fun _ => (0:R))
  rw [sum_zero] at h
  have hp := natPos (R := R) hk
  have h1 := posCancel (a := avg k (fun _ => 0)) (c := 0) hp (by grind)
  have h2 := posCancel (a := 0) (c := avg k (fun _ => 0)) hp (by grind)
  grind

theorem avgAdd (k : Nat) (f g : R → R) :
    avg k (fun x => f x + g x) = avg k f + avg k g := by
  unfold avg
  rw [sum_add]
  simp only [Field.div_eq_mul_inv]
  grind

theorem avgMul (k : Nat) (a : R) (f : R → R) :
    avg k (fun x => a * f x) = a * avg k f := by
  unfold avg
  rw [sum_mul]
  simp only [Field.div_eq_mul_inv]
  grind

theorem intervalAvg {a b : R} (hab : a ≤ b) {k : Nat} (hk : 0 < k)
    (ha : -natR k ≤ a) (hb : b ≤ natR k) {d : R} (hd : 1 ≤ natR k*d) :
    let m := avg k (fun x => ind (a ≤ x ∧ x ≤ b))
    b-a-d ≤ m ∧ m ≤ b-a+d := by
  have h1 := cutAvg hk ha (le_trans hab hb) (fun x => x < a)
    (fun _ h => h) (fun _ h => Preorder.le_of_lt h) hd
  have h2 := cutAvg hk (le_trans ha hab) hb (fun x => x ≤ b)
    (fun _ h => Preorder.le_of_lt h) (fun _ h => h) hd
  have he : (fun x => (ind (x ≤ b):R)) =
      (fun x => ind (x < a) + ind (a ≤ x ∧ x ≤ b)) := by
    funext x
    unfold ind
    split <;> split <;> split <;> grind
  rw [he,avgAdd] at h2
  dsimp only
  grind

theorem avgNonneg {k : Nat} (hk : 0 < k) (p : R → Prop) :
    0 ≤ avg k (fun x => (ind (p x):R)) := by
  rw [← avgZero hk]
  apply avgMono hk
  intro x _
  unfold ind
  split <;> grind

theorem intervalCompare {k m : Nat} (hk : 0 < k) (hm : 0 < m) {D d : R}
    (hDk : D ≤ natR k) (hDm : D ≤ natR m) (hd : 0 < d)
    (hdk : 1 ≤ natR k*d) (hdm : 1 ≤ natR m*d)
    (p : R → Prop) (hp : interval p) (hb : ∀ x, p x → -D ≤ x ∧ x ≤ D) :
    avg k (fun x => (ind (p x):R)) ≤ avg m (fun x => ind (p x)) + 2*d := by
  let ys := (pts (R := R) k).filter (fun x => decide (p x))
  have mem : ∀ x, x ∈ ys ↔ x ∈ pts k ∧ p x := by
    intro x
    simp [ys]
  by_cases h : ∃ x, x ∈ ys
  · obtain ⟨x,hx⟩ := h
    obtain ⟨a,ha,hmin⟩ := minMember ys (fun t => t) hx
    obtain ⟨b,hb',hmax⟩ := minMember ys (fun t => -t) hx
    have pa := ((mem _).mp ha).2
    have pb := ((mem _).mp hb').2
    have ha' := hb a pa
    have hb'' := hb b pb
    have hab : a ≤ b := hmin b hb'
    have hk' := intervalAvg hab hk (by grind) (by grind) hdk
    have hm' := intervalAvg hab hm (by grind) (by grind) hdm
    have hk1 : avg k (fun t => (ind (p t):R)) ≤ avg k (fun t => ind (a ≤ t ∧ t ≤ b)) := by
      apply avgMono hk
      intro t ht
      apply indMono
      intro pt
      have ht' := (mem t).mpr ⟨ht,pt⟩
      have := hmax t ht'
      exact ⟨hmin t ht',by grind⟩
    have hm1 : avg m (fun t => (ind (a ≤ t ∧ t ≤ b):R)) ≤ avg m (fun t => ind (p t)) := by
      apply avgMono hm
      intro t _
      exact indMono (fun ht => hp a b t pa pb ht.1 ht.2)
    dsimp only at hk' hm'
    grind
  · have hk' : avg k (fun t => (ind (p t):R)) ≤ avg k (fun _ => 0) := by
      apply avgMono hk
      intro t ht
      have h0 : ¬p t := fun h' => h ⟨t,(mem _).mpr ⟨ht,h'⟩⟩
      rw [ind,if_neg h0]
      exact le_refl _
    rw [avgZero hk] at hk'
    have := avgNonneg (R := R) hm p
    grind

theorem avgComm (k m : Nat) (f : R → R → R) :
    avg k (fun x => avg m (f x)) = avg m (fun y => avg k (fun x => f x y)) := by
  have he : ∀ (n : Nat) (g : R → R), avg n g = (1/natR n)*vsum (pts n) g := by
    intro n g
    unfold avg
    simp only [Field.div_eq_mul_inv]
    grind
  simp only [he]
  rw [sum_mul,sum_mul,sum_switch _ _ f]
  grind

theorem quadEq (k : Nat) (f : P R → R) (hk : 0 < k) :
    quad f k = avg k (fun x => avg k (fun y => f (x,y))) := by
  · have hp := natPos (R := R) hk
    have hh : (natR k:R)*natR k * quad f k =
        vsum (pts k) (fun x => vsum (pts k) (fun y => f (x,y))) := by
      unfold quad pts
      rw [divCancel _ _ (OrderedRing.mul_pos hp hp)]
      simp only [sumMap,absc]
    have h2 := avgScale hk (fun x => avg k (fun y => f (x,y)))
    have h3 := congrArg (fun w => (natR k:R)*w) h2
    have h4 : (natR k:R) * vsum (pts k) (fun x => avg k (fun y => f (x,y))) =
        vsum (pts k) (fun x => vsum (pts k) (fun y => f (x,y))) := by
      rw [← sum_mul]
      exact vsumCongr _ (fun x _ => avgScale hk (fun y => f (x,y)))
    have h5 := OrderedRing.mul_pos hp hp
    have aux : ∀ x y : R, natR k*natR k*x = natR k*natR k*y → x = y := by
      intro x y h
      have := posCancel (a := x) (c := y) h5 (by grind)
      have := posCancel (a := y) (c := x) h5 (by grind)
      grind
    apply aux
    grind

end
end PlanarLJ.Analysis
