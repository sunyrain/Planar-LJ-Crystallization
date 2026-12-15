import LJ.Bulk

/-!
An elementary finite-dimensional compactness argument over RealField.
An approach records properties that hold eventually. Refining it
preserves all earlier limits. It suffices to choose a cluster value
for each of finitely many bounded scalar observables.
-/
namespace PlanarLJ.Compact
open Std Lean.Grind Classical PlanarLJ.Model
noncomputable section

structure Approach (I : Type) where
  ev : (I → Prop) → Prop
  top : ev (fun _ => True)
  inhabit : ∀ {p}, ev p → ∃ i, p i
  mono : ∀ {p q}, ev p → (∀ i, p i → q i) → ev q
  joint : ∀ {p q}, ev p → ev q → ev (fun i => p i ∧ q i)

variable {I J : Type}
def Finer (G F : Approach I) : Prop := ∀ p, F.ev p → G.ev p

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {F G : Approach I}

def Near (F : Approach I) (f : I → R) (a : R) : Prop :=
  ∀ d : R, 0 < d → F.ev (fun i => a - d < f i ∧ f i < a + d)

theorem fixed {a : R} : Near F (fun _ => a) a := by
  intro d hd
  exact F.mono F.top (by intro i _; grind)

omit [LE R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem refineNear {f : I → R} {a : R} (hf : Near F f a) (hg : Finer G F) :
    Near G f a := fun d hd => hg _ (hf d hd)

theorem upper {f : I → R} {a b : R} (hf : Near F f a) (hu : F.ev (fun i => f i ≤ b)) :
    a ≤ b := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨i,⟨hl,_⟩,hh⟩ := F.inhabit (F.joint (hf (a-b) (by grind)) hu)
  grind

theorem lower {f : I → R} {a b : R} (hf : Near F f a) (hl : F.ev (fun i => b ≤ f i)) :
    b ≤ a := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨i,⟨_,hu⟩,hh⟩ := F.inhabit (F.joint (hf (b-a) (by grind)) hl)
  grind

theorem eq_limit {f : I → R} {a b : R} (hf : Near F f a) (he : ∀ i, f i = b) :
    a = b := by
  have hx : F.ev (fun i => f i ≤ b) := F.mono F.top (by intro i _; rw [he]; grind)
  have hy : F.ev (fun i => b ≤ f i) := F.mono F.top (by intro i _; rw [he]; grind)
  have := upper hf hx
  have := lower hf hy
  grind

theorem halfPos {d : R} (h : 0 < d) : 0 < d/2 := by
  have h2 := twiceHalf d
  grind

theorem add {f g : I → R} {a b : R} (hf : Near F f a) (hg : Near F g b) :
    Near F (fun i => f i + g i) (a+b) := by
  intro d hd
  have h2 := twiceHalf d
  apply F.mono (F.joint (hf _ (halfPos hd)) (hg _ (halfPos hd)))
  intro i h
  grind

theorem sub {f g : I → R} {a b : R} (hf : Near F f a) (hg : Near F g b) :
    Near F (fun i => f i - g i) (a-b) := by
  intro d hd
  have h2 := twiceHalf d
  apply F.mono (F.joint (hf _ (halfPos hd)) (hg _ (halfPos hd)))
  intro i h
  grind

theorem absBounds (a : R) : -modR a ≤ a ∧ a ≤ modR a ∧ 0 ≤ modR a := by
  unfold modR
  split <;> grind

theorem mulSmall {x y t c : R} (hx : -t < x ∧ x < t) (hy : -c ≤ y ∧ y ≤ c)
    (hc : 0 < c) : -c*t < x*y ∧ x*y < c*t := by
  have hn : 0 < t := by grind
  by_cases h : 0 ≤ x
  · have h1 := OrderedRing.mul_le_mul_of_nonneg_left hy.1 h
    have h2 := OrderedRing.mul_le_mul_of_nonneg_left hy.2 h
    have h3 := OrderedRing.mul_lt_mul_of_pos_left hx.2 hc
    grind
  · have h1 := OrderedRing.mul_le_mul_of_nonneg_left hy.1 (by grind : 0 ≤ -x)
    have h2 := OrderedRing.mul_le_mul_of_nonneg_left hy.2 (by grind : 0 ≤ -x)
    have h3 := OrderedRing.mul_lt_mul_of_pos_left hx.1 hc
    grind

theorem mul {f g : I → R} {a b : R} (hf : Near F f a) (hg : Near F g b) :
    Near F (fun i => f i * g i) (a*b) := by
  intro d hd
  let c := modR a + modR b + 1
  have ha := absBounds a
  have hb := absBounds b
  have hc : 0 < c := by grind
  let t := d/(2*c)
  have ht : 2*c*t = d := divCancel d (2*c) (by grind)
  have ht0 : 0 < t := by
    apply Classical.byContradiction
    intro hn
    have hh := OrderedRing.mul_le_mul_of_nonneg_left (by grind : t ≤ 0) (by grind : 0 ≤ 2*c)
    grind
  apply F.mono (F.joint (F.joint (hf t ht0) (hg t ht0)) (hg 1 (by grind)))
  intro i h
  have h1 := mulSmall (x := f i - a) (y := g i) (t := t) (by grind) (by grind) hc
  have h2 := mulSmall (x := g i - b) (y := a) (t := t) (by grind) (by grind) hc
  grind

theorem sum {f : I → J → R} {g : J → R} (X : List J)
    (h : ∀ j ∈ X, Near F (fun i => f i j) (g j)) :
    Near F (fun i => vsum X (f i)) (vsum X g) := by
  induction X with
  | nil => exact fixed
  | cons j js ih =>
    exact add (h j List.mem_cons_self) (ih (fun k hk => h k (List.mem_cons_of_mem j hk)))

theorem cluster {root : R → R} (hr : RealField R root)
    {f : I → R} {a b : R}
    (hb : F.ev (fun i => a ≤ f i ∧ f i ≤ b)) :
    ∃ G : Approach I, Finer G F ∧ ∃ z, Near G f z := by
  let S := fun x : R => F.ev (fun i => x ≤ f i)
  have ha : S a := F.mono hb (fun _ h => h.1)
  have hbu : ∀ x, S x → x ≤ b := by
    intro x hx
    obtain ⟨i,h1,h2⟩ := F.inhabit (F.joint hx hb)
    exact le_trans h1 h2.2
  obtain ⟨z,hup,hl⟩ := hr.1 S ⟨a,ha⟩ ⟨b,hbu⟩
  have hbelo : ∀ d : R, 0 < d → F.ev (fun i => z-d < f i) := by
    intro d hd
    have hx : ∃ x, S x ∧ z-d < x := by
      apply Classical.byContradiction
      intro hn
      have hu : ∀ x, S x → x ≤ z-d := by
        intro x hx
        have hn' : ¬ z-d < x := fun h => hn ⟨x,hx,h⟩
        grind
      have := hl _ hu
      grind
    obtain ⟨x,hx,h⟩ := hx
    exact F.mono hx (fun _ hi => Preorder.lt_of_lt_of_le h hi)
  let ev := fun p : I → Prop =>
    ∃ d : R, 0 < d ∧ F.ev (fun i => f i < z + d → p i)
  have hfiner : ∀ p, F.ev p → ev p :=
    fun p h => ⟨1,by grind,F.mono h (fun _ hi _ => hi)⟩
  have he : ∀ {p}, ev p → ∃ i, p i := by
    rintro p ⟨d,hd,h⟩
    apply Classical.byContradiction
    intro hn
    have hu : S (z+d) := by
      apply F.mono h
      intro i hi
      have hn' : ¬ f i < z+d := fun hh => hn ⟨i,hi hh⟩
      grind
    have := hup _ hu
    grind
  have hm : ∀ {p q}, ev p → (∀ i, p i → q i) → ev q := by
    rintro p q ⟨d,hd,h⟩ hp
    exact ⟨d,hd,F.mono h (fun i hi hh => hp i (hi hh))⟩
  have hj : ∀ {p q}, ev p → ev q → ev (fun i => p i ∧ q i) := by
    rintro p q ⟨d,hd,h⟩ ⟨e,he',h'⟩
    by_cases hde : d ≤ e
    · exact ⟨d,hd,F.mono (F.joint h h') (fun i hi hh => ⟨hi.1 hh,hi.2 (by grind)⟩)⟩
    · exact ⟨e,he',F.mono (F.joint h h') (fun i hi hh => ⟨hi.1 (by grind),hi.2 hh⟩)⟩
  let G : Approach I := ⟨ev,hfiner _ F.top,he,hm,hj⟩
  refine ⟨G,hfiner,z,?_⟩
  intro d hd
  exact ⟨d,hd,F.mono (hbelo d hd) (fun _ hi hh => ⟨hi,hh⟩)⟩

theorem finiteCluster {root : R → R} (hr : RealField R root)
    (L : List J) (f : I → J → R) {a b : R}
    (hb : ∀ j ∈ L, F.ev (fun i => a ≤ f i j ∧ f i j ≤ b)) :
    ∃ G : Approach I, Finer G F ∧ ∃ z : J → R, ∀ j ∈ L, Near G (fun i => f i j) (z j) := by
  induction L with
  | nil => exact ⟨F,fun _ h => h,fun _ => 0,by simp⟩
  | cons j L ih =>
    obtain ⟨H,hH,w,hw⟩ := ih (fun k hk => hb k (List.mem_cons_of_mem j hk))
    obtain ⟨G,hG,v,hv⟩ := cluster hr (hH _ (hb j List.mem_cons_self))
    refine ⟨G,fun p h => hG p (hH p h),fun k => if k = j then v else w k,?_⟩
    intro k hk
    by_cases h : k = j
    · subst k
      simpa using hv
    · have hk' := (List.mem_cons.mp hk).resolve_left h
      simpa only [if_neg h] using refineNear (hw k hk') hG

def minimize (i0 : I) (cost : I → R) : Approach I where
  ev p := ∃ i, ∀ j, cost j ≤ cost i → p j
  top := ⟨i0,fun _ _ => trivial⟩
  inhabit := by
    rintro p ⟨i,h⟩
    exact ⟨i,h i (le_refl _)⟩
  mono := by
    rintro p q ⟨i,h⟩ hp
    exact ⟨i,fun j hj => hp j (h j hj)⟩
  joint := by
    rintro p q ⟨i,h⟩ ⟨j,h'⟩
    cases le_total (a := cost i) (b := cost j) with
    | inl hi => exact ⟨i,fun k hk => ⟨h k hk,h' k (le_trans hk hi)⟩⟩
    | inr hj => exact ⟨j,fun k hk => ⟨h k (le_trans hk hj),h' k hk⟩⟩

theorem minimalLimit {i0 : I} {cost : I → R} {v : R} (h : Finer G (minimize i0 cost))
    (hn : Near G cost v) (j : I) : v ≤ cost j :=
  upper hn (h _ ⟨j,fun _ hj => hj⟩)

end
end PlanarLJ.Compact
