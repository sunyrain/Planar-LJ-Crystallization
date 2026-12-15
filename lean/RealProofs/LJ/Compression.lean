import LJ.Bulk

/-!
Monotone coordinate compression. Sort each coordinate and shorten only
gaps larger than L. Every changed pair distance stays at least L, where
the Lennard-Jones potential is increasing. This gives bounded competitors
for the unrestricted problem without assuming existence of minimizers.
-/
namespace PlanarLJ.Box
open Std Lean.Grind Classical PlanarLJ.Model
noncomputable section
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

def Clips (L s t : R) : Prop := 0 ≤ t ∧ t ≤ s ∧ (s = t ∨ L ≤ t)
def Good (L : R) (xs : List R) (f : R → R) : Prop :=
  (∀ x ∈ xs, 0 ≤ f x ∧ f x ≤ natR xs.length * L) ∧
  ∀ x ∈ xs, ∀ y ∈ xs, x ≤ y → Clips L (y-x) (f y - f x)

theorem clipAdd {L a b u v : R} (ha : Clips L a u) (hb : Clips L b v) :
    Clips L (a+b) (u+v) := by
  unfold Clips at *
  grind

theorem sortedClip (L : R) (hL : 0 < L) (x : R) (xs : List R)
    (hs : (x::xs).Pairwise (fun a b => a ≤ b)) :
    ∃ f : R → R, f x = 0 ∧ Good L (x::xs) f := by
  induction xs generalizing x with
  | nil =>
    refine ⟨fun _ => 0,rfl,?_⟩
    have h := geOne (R := R) 0
    have hn := OrderedRing.mul_pos (by grind : 0 < (natR 1:R)) hL
    simp only [Good,List.length_cons,List.length_nil,List.mem_singleton,Clips]
    grind
  | cons y ys ih =>
    obtain ⟨hx,hy⟩ := List.pairwise_cons.mp hs
    obtain ⟨f,hf,hgood⟩ := ih y hy
    have hxy := hx y List.mem_cons_self
    let d := if y-x ≤ L then y-x else L
    have hd : Clips L (y-x) d ∧ d ≤ L := by
      unfold d Clips
      split <;> grind
    let g := fun z : R => if z = x then 0 else d + f z
    have hg : g x = 0 := by simp [g]
    have hrest : ∀ z ∈ y::ys, g z = d + f z := by
      intro z hz
      have hyz : y ≤ z := by
        rcases List.mem_cons.mp hz with he|hm
        · rw [he]; exact le_refl _
        · exact (List.pairwise_cons.mp hy).1 z hm
      by_cases he : z = x
      · have he' : x = y := by grind
        have h0 : d = 0 := by unfold Clips at hd; grind
        rw [he,hg,h0,he',hf]
        grind
      · simp [g,he]
    have hfirst : ∀ z ∈ y::ys, Clips L (z-x) (g z - g x) := by
      intro z hz
      have hyz : y ≤ z := by
        rcases List.mem_cons.mp hz with he|hm
        · rw [he]; exact le_refl _
        · exact (List.pairwise_cons.mp hy).1 z hm
      have h := clipAdd hd.1 (hgood.2 y List.mem_cons_self z hz hyz)
      rw [hrest z hz,hg]
      rw [hf] at h
      unfold Clips at *
      grind
    refine ⟨g,hg,?_,?_⟩
    · intro z hz
      rw [List.length_cons,embedSucc]
      have hbase := hgood.1 y List.mem_cons_self
      rcases List.mem_cons.mp hz with he|hm
      · rw [he,hg]
        grind
      · have h := hgood.1 z hm
        rw [hrest z hm]
        unfold Clips at hd
        grind
    · intro a ha b hb hab
      rcases List.mem_cons.mp ha with ha|ha
      · subst a
        rcases List.mem_cons.mp hb with hb|hb
        · subst b
          unfold Clips
          grind
        · exact hfirst b hb
      · rcases List.mem_cons.mp hb with hb|hb
        · have hxa := hx a ha
          have e : a = b := by grind
          rw [e]
          unfold Clips
          grind
        · have h := hgood.2 a ha b hb hab
          rw [hrest a ha,hrest b hb]
          unfold Clips at *
          grind

theorem clipExists (L : R) (hL : 0 < L) (xs : List R) : ∃ f, Good L xs f := by
  let cmp := fun a b : R => decide (a ≤ b)
  have ht : ∀ a b c, cmp a b = true → cmp b c = true → cmp a c = true := by
    simp only [cmp,decide_eq_true_eq]
    exact fun _ _ _ h h' => le_trans h h'
  have hu : ∀ a b, (cmp a b || cmp b a) = true := by
    simp only [cmp,Bool.or_eq_true,decide_eq_true_eq]
    exact fun _ _ => le_total
  have hs := List.sorted_mergeSort ht hu xs
  simp only [cmp,decide_eq_true_eq] at hs
  have hp : ∀ l : List R, l.Pairwise (fun a b => a ≤ b) → ∃ f, Good L l f := by
    intro l hl
    cases l with
    | nil => exact ⟨fun _ => 0,by simp [Good]⟩
    | cons x ys =>
      obtain ⟨f,_,h⟩ := sortedClip L hL x ys hl
      exact ⟨f,h⟩
  obtain ⟨f,h⟩ := hp _ hs
  exact ⟨f,by simpa only [Good,List.mem_mergeSort,List.length_mergeSort] using h⟩

theorem squareMono {x y : R} (hx : 0 ≤ x) (hxy : x ≤ y) : x*x ≤ y*y := by
  have hy : 0 ≤ y := by grind
  have h := OrderedRing.mul_le_mul_of_nonneg_left hxy hx
  have h' := OrderedRing.mul_le_mul_of_nonneg_right hxy hy
  grind

theorem coordSquare {L : R} (hL : 0 < L) {xs : List R} {f : R → R}
    (h : Good L xs f) (x y : R) (hx : x ∈ xs) (hy : y ∈ xs) :
    Clips (L*L) ((x-y)*(x-y)) ((f x-f y)*(f x-f y)) := by
  have aux : ∀ u v, Clips L u v → Clips (L*L) (u*u) (v*v) := by
    intro u v hv
    obtain ⟨h1,h2,h3⟩ := hv
    refine ⟨OrderedRing.mul_nonneg h1 h1,squareMono h1 h2,?_⟩
    cases h3 with
    | inl he => exact Or.inl (by rw [he])
    | inr hl => exact Or.inr (squareMono (Preorder.le_of_lt hL) hl)
  cases le_total (a := x) (b := y) with
  | inl hxy =>
    have hh := aux _ _ (h.2 x hx y hy hxy)
    clear aux h
    rw [show (x-y)*(x-y) = (y-x)*(y-x) by grind,
      show (f x-f y)*(f x-f y) = (f y-f x)*(f y-f x) by grind]
    exact hh
  | inr hyx => exact aux _ _ (h.2 y hy x hx hyx)

theorem alphaPositive (B : Bulk R) (h : B.correct) : 0 < alpha B := by
  have h1 := h.2.2.1
  have h2 := h.2.2.2.1
  have he : B.z12 * alpha B = B.z6 := divCancel _ _ h2
  apply Classical.byContradiction
  intro hn
  have := OrderedRing.mul_le_mul_of_nonneg_left (by grind : alpha B ≤ 0) (Preorder.le_of_lt h2)
  grind

theorem squarePos (x y : P R) (h : x ≠ y) : 0 < d2 x y := by
  unfold d2 norm2 csub dot
  simp only
  have hx : 0 ≤ (x.1-y.1)^2 := OrderedRing.sq_nonneg
  have hy : 0 ≤ (x.2-y.2)^2 := OrderedRing.sq_nonneg
  by_cases h1 : x.1 = y.1
  · have h2 : x.2 - y.2 ≠ 0 := by
      intro he
      exact h (Prod.ext h1 (by grind))
    have hh := OrderedRing.sq_pos h2
    grind
  · have hh := OrderedRing.sq_pos (by grind : x.1-y.1 ≠ 0)
    grind

theorem cubePos {t : R} (ht : 0 < t) : 0 < t^3 := by
  have h := OrderedRing.mul_pos (OrderedRing.mul_pos ht ht) ht
  grind

theorem ratioPositive {a t : R} (ha : 0 < a) (ht : 0 < t) : 0 < a/t^3 := by
  have h := cubePos ht
  have he := divCancel a _ h
  apply Classical.byContradiction
  intro hn
  have := OrderedRing.mul_le_mul_of_nonneg_left (by grind : a/t^3 ≤ 0) (Preorder.le_of_lt h)
  grind

theorem clipLJ {a t u : R} (ha : 0 < a) (h : Clips ((a+1)*(a+1)) t u) :
    lj a u ≤ lj a t := by
  rcases h.2.2 with he|hl
  · rw [he]; exact le_refl _
  have htu := h.2.1
  have hsq : 0 ≤ a^2 := OrderedRing.sq_nonneg
  have hu : 1 ≤ u := by grind
  have hu0 : 0 < u := by grind
  have ht0 : 0 < t := by grind
  have h3 := cubeMono (Preorder.le_of_lt hu0) htu
  have hu2 := OrderedRing.mul_le_mul_of_nonneg_right hu (Preorder.le_of_lt hu0)
  have hu3 := OrderedRing.mul_le_mul_of_nonneg_right hu
    (OrderedRing.mul_nonneg (Preorder.le_of_lt hu0) (Preorder.le_of_lt hu0))
  have hc := divCancel a _ (cubePos hu0)
  have hd := divCancel a _ (cubePos ht0)
  have r1 : a/u^3 ≤ 1 := by apply posCancel (cubePos hu0); grind
  have r2 : a/t^3 ≤ a/u^3 := by
    apply posCancel (cubePos ht0)
    have := OrderedRing.mul_le_mul_of_nonneg_right h3 (Preorder.le_of_lt (ratioPositive ha hu0))
    grind
  have hh := squareMono (by grind : 0 ≤ 1-a/u^3) (by grind : 1-a/u^3 ≤ 1-a/t^3)
  unfold lj
  grind

theorem sumCompare {I : Type} (X : List I) (f g : I → R) (h : ∀ i ∈ X, f i ≤ g i) :
    vsum X f ≤ vsum X g := by
  induction X with
  | nil => exact le_refl _
  | cons i is ih =>
    have hp := h i List.mem_cons_self
    have ht := ih (fun j hj => h j (List.mem_cons_of_mem i hj))
    change f i + vsum is f ≤ g i + vsum is g
    grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem sumMap {I J : Type} (X : List I) (f : I → J) (g : J → R) :
    vsum (X.map f) g = vsum X (fun x => g (f x)) := by
  unfold vsum
  rw [List.foldr_map]

def inBox (B : Bulk R) (n : Nat) (p : P R) : Prop :=
  0 ≤ p.1 ∧ p.1 ≤ natR n * (alpha B+1) ∧
  0 ≤ p.2 ∧ p.2 ≤ natR n * (alpha B+1)

theorem compress (B : Bulk R) (hb : B.correct) {n : Nat} {X : Config R}
    (hx : admissible n X) :
    ∃ Y, admissible n Y ∧ (∀ y ∈ Y, inBox B n y) ∧ energy B Y ≤ energy B X := by
  have ha := alphaPositive B hb
  let L := alpha B + 1
  have hL : 0 < L := by grind
  obtain ⟨f,hf⟩ := clipExists L hL (X.map Prod.fst)
  obtain ⟨g,hg⟩ := clipExists L hL (X.map Prod.snd)
  let T := fun x : P R => (f x.1,g x.2)
  have hclip : ∀ x ∈ X, ∀ y ∈ X, Clips (L*L) (d2 x y) (d2 (T x) (T y)) := by
    intro x h1 y h2
    exact clipAdd
      (coordSquare hL hf _ _ (List.mem_map_of_mem (f := Prod.fst) h1)
        (List.mem_map_of_mem (f := Prod.fst) h2))
      (coordSquare hL hg _ _ (List.mem_map_of_mem (f := Prod.snd) h1)
        (List.mem_map_of_mem (f := Prod.snd) h2))
  have hi : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → T x ≠ T y := by
    intro x h1 y h2 hn he
    have hp := squarePos x y hn
    have hp' := OrderedRing.mul_pos hL hL
    have h := (hclip x h1 y h2).2.2
    rw [he] at h
    have hz : d2 (T y) (T y) = 0 := by
      unfold d2 norm2 dot csub
      simp only
      grind
    grind
  refine ⟨X.map T,⟨?_,by rw [List.length_map,hx.2]⟩,?_,?_⟩
  · unfold List.Nodup
    rw [List.pairwise_map]
    exact List.Pairwise.imp_of_mem (fun h1 h2 hn => hi _ h1 _ h2 hn) hx.1
  · intro y hy
    obtain ⟨x,hx',rfl⟩ := List.mem_map.mp hy
    have h1 := hf.1 _ (List.mem_map_of_mem (f := Prod.fst) hx')
    have h2 := hg.1 _ (List.mem_map_of_mem (f := Prod.snd) hx')
    rw [List.length_map,hx.2] at h1 h2
    exact ⟨h1.1,h1.2,h2.1,h2.2⟩
  · apply posCancel (by grind : (0:R) < 2)
    unfold energy
    rw [twiceHalf,twiceHalf,sumMap]
    apply sumCompare
    intro x h1
    rw [sumMap]
    apply sumCompare
    intro y h2
    by_cases he : x = y
    · subst y
      simp [pair]
      <;> exact le_refl _
    · rw [pair,pair,if_neg (hi x h1 y h2 he),if_neg he]
      exact clipLJ ha (hclip x h1 y h2)

end
end PlanarLJ.Box
