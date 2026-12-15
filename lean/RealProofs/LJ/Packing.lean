import LJ.Upper

/-!
An elementary packing estimate for separated sets in the plane.
The proof partitions the coefficient box into small Cartesian cells.
All counts are proved by induction on finite lists and grid dimensions.
-/
namespace PlanarLJ.Analysis
open Std Lean.Grind Classical PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Existence PlanarLJ.Extraction
noncomputable section
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

def Sep (s : R) (X : Config R) : Prop :=
  X.Nodup ∧ ∀ x ∈ X, ∀ y ∈ X, x ≠ y → s*s ≤ d2 x y

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem vsumPerm {I : Type} {X Y : List I} (h : X.Perm Y) (f : I → R) :
    vsum X f = vsum Y f := by
  unfold vsum
  exact h.foldr_eq' (by intro x _ y _ z; grind) _

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem vsumCongr {I : Type} (X : List I) {f g : I → R} (hf : ∀ i ∈ X, f i = g i) :
    vsum X f = vsum X g := by
  induction X with
  | nil => rfl
  | cons x xs ih =>
    change f x + vsum xs f = g x + vsum xs g
    rw [hf x List.mem_cons_self, ih (fun i hi => hf i (List.mem_cons_of_mem x hi))]

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem energyPerm (B : Bulk R) {X Y : Config R} (h : X.Perm Y) :
    energy B X = energy B Y := by
  unfold energy
  rw [vsumPerm h]
  have he := vsumCongr Y (f := fun x => vsum X (pair B x))
    (g := fun x => vsum Y (pair B x)) (fun x _ => vsumPerm h (pair B x))
  rw [he]

theorem partition {I : Type} (X : List I) (p : I → Prop) :
    ∃ Y Z : List I, X.Perm (Y ++ Z) ∧ (∀ y ∈ Y, p y) ∧ (∀ z ∈ Z, ¬p z) := by
  let q := fun i => decide (p i)
  refine ⟨_,_,(List.filter_append_perm q X).symm,?_,?_⟩
  · intro y hy
    have hh := (List.mem_filter.mp hy).2
    simpa only [q,decide_eq_true_eq] using hh
  · intro z hz
    have hh := (List.mem_filter.mp hz).2
    simpa only [q,Bool.not_eq_true',decide_eq_false_iff_not] using hh

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem sepPart {s : R} {X Y Z : Config R} (h : Sep s X) (hp : X.Perm (Y ++ Z)) :
    Sep s Y ∧ Sep s Z ∧ (∀ y ∈ Y, y ∈ X) ∧ (∀ z ∈ Z, z ∈ X) := by
  obtain ⟨h1,h2,_⟩ := List.nodup_append.mp (hp.nodup h.1)
  have hy : ∀ y ∈ Y, y ∈ X := fun y hm =>
    hp.mem_iff.mpr (List.mem_append.mpr (Or.inl hm))
  have hz : ∀ z ∈ Z, z ∈ X := fun z hm =>
    hp.mem_iff.mpr (List.mem_append.mpr (Or.inr hm))
  exact ⟨⟨h1,fun x hx y hy' => h.2 x (hy x hx) y (hy y hy')⟩,
    ⟨h2,fun x hx y hy' => h.2 x (hz x hx) y (hz y hy')⟩,hy,hz⟩

theorem lengthPart {I : Type} {X Y Z : List I} (h : X.Perm (Y ++ Z)) :
    X.length = Y.length + Z.length := by rw [h.length_eq,List.length_append]

/-- Coordinates have been multiplied by three. Thus the physical side
    of a cell is 2s/3 and its squared diagonal is 8s²/9. -/
def column (f : P R → R) (s u : R) (m : Nat) (x : P R) : Prop :=
  u ≤ 3*f x ∧ 3*f x ≤ u + 2 * (natR m)*s

theorem colSmall {f : P R → R} {s u : R} {x y : P R}
    (hx : column f s u 1 x) (hy : column f s u 1 y) :
    9*(f x-f y)^2 ≤ 4*s*s := by
  have h1 : (natR 1:R) = 1 := by change (0:R)+1 = 1; grind
  unfold column at hx hy
  rw [h1] at hx hy
  have hp := OrderedRing.mul_nonneg (by grind : 0 ≤ 2*s-3*(f x-f y))
    (by grind : 0 ≤ 2*s+3*(f x-f y))
  grind

theorem oneCell {s u v : R} (hs : 0 < s) {X : Config R} (hx : Sep s X)
    (h : ∀ x ∈ X, column Prod.fst s u 1 x ∧ column Prod.snd s v 1 x) :
    X.length ≤ 1 := by
  cases X with
  | nil => exact Nat.zero_le _
  | cons x X =>
    cases X with
    | nil => exact Nat.le_refl _
    | cons y xs =>
      have h1 : x ∈ x::y::xs := List.mem_cons_self
      have h2 : y ∈ x::y::xs := List.mem_cons_of_mem _ List.mem_cons_self
      have hn : x ≠ y := fun he => (List.nodup_cons.mp hx.1).1
        (List.mem_cons.mpr (Or.inl he))
      have hc := hx.2 x h1 y h2 hn
      have hf := colSmall (h x h1).1 (h y h2).1
      have hg := colSmall (h x h1).2 (h y h2).2
      have hp := OrderedRing.mul_pos hs hs
      unfold d2 norm2 dot csub at hc
      simp only at hc
      grind

theorem columnCount {s : R} (f : P R → R) (Q : P R → Prop)
    (cap : Nat) (_hs : 0 < s)
    (base : ∀ (u : R) (X : Config R), Sep s X →
      (∀ x ∈ X, column f s u 1 x ∧ Q x) → X.length ≤ cap)
    (m : Nat) (hm : 0 < m) (u : R) (X : Config R) (hx : Sep s X)
    (hc : ∀ x ∈ X, column f s u m x ∧ Q x) : X.length ≤ m * cap := by
  induction m generalizing u X with
  | zero => omega
  | succ m ih =>
    by_cases hz : m = 0
    · subst m
      rw [Nat.one_mul]
      exact base u X hx hc
    obtain ⟨Y,Z,hp,hy,hz'⟩ := partition X (fun x => 3*f x ≤ u+2*s)
    obtain ⟨sy,sz,ys,zs⟩ := sepPart hx hp
    have h1 : (natR 1:R) = 1 := by change (0:R)+1 = 1; grind
    have hy' : Y.length ≤ cap := by
      apply base u Y sy
      intro y h
      obtain ⟨⟨hl,_⟩,hq⟩ := hc y (ys y h)
      have hh := hy y h
      exact ⟨⟨hl,by rw [h1]; grind⟩,hq⟩
    have hz'' : Z.length ≤ m*cap := by
      apply ih (by omega) (u+2*s) Z sz
      intro z h
      obtain ⟨⟨_,hu⟩,hq⟩ := hc z (zs z h)
      have hh := hz' z h
      rw [embedSucc] at hu
      exact ⟨⟨by grind,by grind⟩,hq⟩
    rw [lengthPart hp,Nat.succ_mul]
    omega

theorem countBox {s u v : R} (hs : 0 < s) {X : Config R} (hx : Sep s X)
    (m : Nat) (hm : 0 < m)
    (h : ∀ x ∈ X, column Prod.fst s u m x ∧ column Prod.snd s v m x) :
    X.length ≤ m*m := by
  apply columnCount Prod.fst (column Prod.snd s v m) m hs _ m hm u X hx h
  intro a Y hy hh
  have h1 : Y.length ≤ m*1 := by
    apply columnCount Prod.snd (column Prod.fst s a 1) 1 hs _ m hm v Y hy
      (fun x hx' => (hh x hx').symm)
    intro b Z hz hh'
    exact oneCell hs hz (fun x hx' => (hh' x hx').symm)
  omega

theorem coordBound {t a : R} (ht : 0 ≤ t) (h : a*a ≤ t*t) :
    -t ≤ a ∧ a ≤ t := by
  by_cases ha : t < a
  · have h1 := OrderedRing.mul_pos (by grind : 0 < a-t) (by grind : 0 < a+t)
    grind
  · by_cases hb : a < -t
    · have h1 := OrderedRing.mul_pos (by grind : 0 < -a-t) (by grind : 0 < -a+t)
      grind
    · grind

theorem countDisk {s : R} (hs : 0 < s) {X : Config R} (hx : Sep s X)
    (p : P R) (m : Nat) (hm : 0 < m)
    (h : ∀ x ∈ X, d2 p x ≤ (natR m * s)^2) :
    X.length ≤ (3*m)*(3*m) := by
  let t := (natR m:R)*s
  have ht := OrderedRing.mul_nonneg (natNonneg (R := R) m) (Preorder.le_of_lt hs)
  apply countBox (u := 3*(p.1-t)) (v := 3*(p.2-t)) hs hx (3*m) (by omega)
  intro x hmem
  have hd : (p.1-x.1)*(p.1-x.1)+(p.2-x.2)*(p.2-x.2) ≤ t^2 := h x hmem
  have h1 := OrderedRing.sq_nonneg (a := p.1-x.1)
  have h2 := OrderedRing.sq_nonneg (a := p.2-x.2)
  have ha := coordBound (t := t) ht (a := p.1-x.1) (by grind)
  have hb := coordBound (t := t) ht (a := p.2-x.2) (by grind)
  have h3 : (natR 3:R) = 3 := by change (0:R)+1+1+1 = 3; grind
  unfold column
  rw [natMul,h3]
  unfold t at *
  grind

end
end PlanarLJ.Analysis
