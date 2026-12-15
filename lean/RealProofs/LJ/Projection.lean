import LJ.Coverage

/-! A zero-net-force cut cannot be wider than the pairwise equilibrium
distance. Each strip of width four across a minimizing cluster has a
point missing one of its upper quadrant neighbours. -/
namespace PlanarLJ.Analysis
open Std Lean.Grind Classical PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Existence PlanarLJ.Extraction
noncomputable section
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in

theorem forceAntisym (B : Bulk R) (v x y : P R) :
    forceTerm B x v y + forceTerm B y v x = 0 := by
  have h1 : coeff B x y = coeff B y x := by
    by_cases h : x = y
    · subst y; rfl
    rw [coeff,coeff,if_neg h,if_neg (Ne.symm h),distSymm]
  have h2 : dot (csub x y) v = -dot (csub y x) v := by
    unfold dot csub
    simp only
    grind
  unfold forceTerm
  rw [h1,h2,distSymm x y]
  simp only [Field.div_eq_mul_inv]
  grind

theorem forceInternal (B : Bulk R) (v : P R) (X : Config R) :
    vsum X (fun x => vsum X (forceTerm B x v)) = 0 := by
  let f := fun x => fun y => forceTerm B x v y
  have h : vsum X (fun x => vsum X (f x)) +
      vsum X (fun y => vsum X (fun x => f x y)) = 0 := by
    rw [← sum_add]
    apply Eq.trans _ (sum_zero X)
    apply vsumCongr
    intro x _
    rw [← sum_add]
    apply Eq.trans _ (sum_zero X)
    exact vsumCongr X (fun y _ => forceAntisym B v x y)
  rw [← sum_switch X X f] at h
  unfold f at h
  grind

theorem attractive {B : Bulk R} (hb : B.correct) {x y v : P R}
    (hp : dot x v < dot y v) (hd : alpha B < (d2 x y)^3) : 0 < forceTerm B x v y := by
  have hn : x ≠ y := by intro h; subst y; grind
  have ht := squarePos _ _ hn
  have h1 := coeffPoly B x y hn
  have h2 := coeffPos hb x y
  have h3 := alphaPositive B hb
  have h4 := cubePos ht
  have h5 : 0 < coeff B x y := by
    by_cases hz : coeff B x y = 0
    · rw [hz] at h1; grind
    grind
  have h6 : coeff B x y < 1 := by
    apply Classical.byContradiction
    intro hn'
    have := OrderedRing.mul_le_mul_of_nonneg_left (by grind : 1 ≤ coeff B x y) (Preorder.le_of_lt h4)
    grind
  have he : dot (csub y x) v = dot y v-dot x v := by
    unfold dot csub
    simp only
    grind
  have h7 : 0 < dot (csub y x) v/d2 x y := by
    have := divCancel (dot (csub y x) v) _ ht
    apply Classical.byContradiction
    intro h
    have := OrderedRing.mul_le_mul_of_nonneg_left (by grind : dot (csub y x) v/d2 x y ≤ 0)
      (Preorder.le_of_lt ht)
    grind
  exact OrderedRing.mul_pos (OrderedRing.mul_pos (by grind : 0 < 12*coeff B x y)
    (by grind : 0 < 1-coeff B x y)) h7

theorem crossing {B : Bulk R} (hb : B.correct) {n : Nat} {m : R}
    (hm : minimum B n m) {X : Config R} (hx : admissible n X) (he : energy B X = m)
    {v : P R} {t : R} {p q : P R} (hp : p ∈ X) (hq : q ∈ X)
    (hl : dot p v ≤ t) (hu : t < dot q v) :
    ∃ a ∈ X, ∃ b ∈ X, dot a v ≤ t ∧ t < dot b v ∧ (d2 a b)^3 ≤ alpha B := by
  obtain ⟨Y,Z,h,hy,hz⟩ := partition X (fun x => dot x v ≤ t)
  have hY : ∀ x ∈ Y, x ∈ X := fun x xh => h.mem_iff.mpr (List.mem_append.mpr (Or.inl xh))
  have hZ : ∀ x ∈ Z, x ∈ X := fun x xh => h.mem_iff.mpr (List.mem_append.mpr (Or.inr xh))
  have hn : Y.length ≠ 0 := by
    have hp' := List.mem_append.mp (h.mem_iff.mp hp)
    have hg : p ∈ Y := hp'.resolve_right (fun h' => hz _ h' hl)
    exact Nat.ne_of_gt (List.length_pos_of_mem hg)
  have hn' : Z.length ≠ 0 := by
    have hq' := List.mem_append.mp (h.mem_iff.mp hq)
    have hg : q ∈ Z := hq'.resolve_left (fun h' => by have := hy _ h'; grind)
    exact Nat.ne_of_gt (List.length_pos_of_mem hg)
  have htotal : vsum Y (fun x => vsum X (forceTerm B x v)) = 0 := by
    apply Eq.trans _ (sum_zero Y)
    exact vsumCongr Y (fun x h' => forceBalance hm hx he (hY x h') v)
  have hsplit : vsum Y (fun x => vsum X (forceTerm B x v)) =
      vsum Y (fun x => vsum Y (forceTerm B x v) + vsum Z (forceTerm B x v)) := by
    apply vsumCongr
    intro x _
    rw [vsumPerm h,appendSum]
  rw [hsplit,sum_add,forceInternal] at htotal
  apply Classical.byContradiction
  intro hno
  have hpos : 0 < vsum Y (fun x => vsum Z (forceTerm B x v)) := by
    apply positiveSum _ _ hn
    intro a ha
    apply positiveSum _ _ hn'
    intro b hb'
    have h1 := hy a ha
    have h2 : t < dot b v := by have := hz b hb'; grind
    apply attractive hb (by grind)
    have h3 : ¬(d2 a b)^3 ≤ alpha B :=
      fun hi => hno ⟨a,hY a ha,b,hZ b hb',h1,h2,hi⟩
    grind
  grind

theorem projectionGap {B : Bulk R} (hb : B.correct) {n : Nat} {m : R}
    (hm : minimum B n m) {X : Config R} (hx : admissible n X) (he : energy B X = m)
    {v : P R} (hv : unit v) {t : R} {p q : P R} (hp : p ∈ X) (hq : q ∈ X)
    (hl : dot p v ≤ t) (hu : t < dot q v) :
    ∃ b ∈ X, t < dot b v ∧ dot b v ≤ t+2 := by
  obtain ⟨a,_,b,hb',h1,h2,h3⟩ := crossing hb hm hx he hp hq hl hu
  have h4 := alphaTwo hb
  have h5 : d2 a b ≤ 2*2 := by
    apply Classical.byContradiction
    intro hn
    have h6 := cubeMono (by grind : (0:R) ≤ 4) (by grind : 4 ≤ d2 a b)
    grind
  have h6 := (projections (frame hv) (by grind : (0:R) ≤ 2) h5).1
  exact ⟨b,hb',h2,by grind⟩

def supportedAt (X : Config R) (x v : P R) : Prop :=
  (∃ y ∈ X, d2 x y ≤ 4 ∧ cross v x < cross v y ∧ dot x v ≤ dot y v) ∧
   ∃ y ∈ X, d2 x y ≤ 4 ∧ cross v x < cross v y ∧ dot y v ≤ dot x v

def exposed (X : Config R) (x : P R) : Prop :=
  ∃ v, unit v ∧ ¬supportedAt X x v

theorem exposedStrip {B : Bulk R} (hb : B.correct) {n : Nat} {m : R}
    (hm : minimum B n m) {X : Config R} (hx : admissible n X) (he : energy B X = m)
    {v : P R} (hv : unit v) {t : R} {p q : P R} (hp : p ∈ X) (hq : q ∈ X)
    (hl : dot p v ≤ t) (hu : t < dot q v) :
    ∃ b ∈ X, t < dot b v ∧ dot b v ≤ t+4 ∧ exposed X b := by
  obtain ⟨a,ha,h1,h2⟩ := projectionGap hb hm hx he hv hp hq hl hu
  let good := fun x => t < dot x v ∧ dot x v ≤ t+4
  obtain ⟨Y,Z,h,hy,hz⟩ := partition X good
  have hmem : ∀ x ∈ X, good x → x ∈ Y := fun x hm hg =>
    (List.mem_append.mp (h.mem_iff.mp hm)).resolve_right (fun hh => hz _ hh hg)
  obtain ⟨b,hb',hmax⟩ := minMember Y (fun x => -cross v x) (hmem a ha ⟨h1,by grind⟩)
  obtain ⟨h3,h4⟩ := hy b hb'
  refine ⟨b,h.mem_iff.mpr (List.mem_append.mpr (Or.inl hb')),h3,h4,v,hv,?_⟩
  intro hsup
  by_cases hmid : dot b v ≤ t+2
  · obtain ⟨z,hm',hd,hc,hp'⟩ := hsup.1
    have hdist := (projections (frame hv) (by grind : (0:R) ≤ 2) (by grind : d2 b z ≤ 2*2)).1
    have := hmax z (hmem z hm' ⟨by grind,by grind⟩)
    grind
  · obtain ⟨z,hm',hd,hc,hp'⟩ := hsup.2
    have hdist := (projections (frame hv) (by grind : (0:R) ≤ 2) (by grind : d2 b z ≤ 2*2)).1
    have := hmax z (hmem z hm' ⟨by grind,by grind⟩)
    grind

theorem intervalCount {I : Type} (f : I → R) (X : List I) {a b : R}
    (hc : ∀ t, a ≤ t → t < b → ∃ x ∈ X, t < f x ∧ f x ≤ t+4) :
    b ≤ a+4*natR X.length := by
  suffices h : ∀ k : Nat, ∀ Y : List I, Y.length = k → ∀ u : R,
      (∀ t, u ≤ t → t < b → ∃ x ∈ Y, t < f x ∧ f x ≤ t+4) →
      b ≤ u+4*natR k from h _ _ rfl a hc
  intro k
  induction k with
  | zero =>
    intro Y hl u he
    rw [show (natR 0:R) = 0 from rfl]
    have hh := List.eq_nil_of_length_eq_zero hl
    apply Classical.byContradiction
    intro hn
    obtain ⟨x,hx,_⟩ := he u (le_refl _) (by grind)
    simp [hh] at hx
  | succ k ih =>
    intro Y hl u he
    rw [embedSucc]
    by_cases h : u < b
    · obtain ⟨x,hx,_,hup⟩ := he _ (le_refl _) h
      obtain ⟨y,hy,hmin⟩ := minMember Y f hx
      obtain ⟨A,C,hac⟩ := List.mem_iff_append.mp hy
      have hp : Y.Perm (y::(C++A)) := by rw [hac]; exact List.perm_append_comm
      have ht : (C++A).length = k := by
        have hh := hp.length_eq
        rw [List.length_cons] at hh
        omega
      have hsmall := hmin x hx
      have h1 := ih (C++A) ht (u+4) (by
        intro t ht' htb
        obtain ⟨z,hz,htz,hzt⟩ := he t (by grind) htb
        have hn : z ≠ y := by intro h'; subst z; grind
        exact ⟨z,(List.mem_cons.mp (hp.mem_iff.mp hz)).resolve_left hn,htz,hzt⟩)
      grind
    · have := natNonneg (R := R) k
      grind

theorem projectedBound {B : Bulk R} (hb : B.correct) {n : Nat} {m : R}
    (hm : minimum B n m) {X : Config R} (hx : admissible n X) (he : energy B X = m)
    {v : P R} (hv : unit v) {a : R} {p q : P R} (hp : p ∈ X) (hq : q ∈ X)
    (hl : dot p v ≤ a) {Y : Config R}
    (hY : ∀ x ∈ X, a < dot x v → exposed X x → x ∈ Y) :
    dot q v ≤ a + 4*natR Y.length := by
  apply intervalCount (fun x => dot x v)
  intro t h1 h2
  obtain ⟨z,hz,h3,h4,h5⟩ := exposedStrip hb hm hx he hv hp hq (le_trans hl h1) h2
  exact ⟨z,hY z hz (by grind) h5,h3,h4⟩

end
end PlanarLJ.Analysis
