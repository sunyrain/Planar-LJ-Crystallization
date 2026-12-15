import LJ.Thermodynamic

/-!
The square exhaustion enumerates each site once. Its restriction to a
bounded, rotated, half-open square is finite and stabilizes.
-/
namespace PlanarLJ.Analysis
open Std Lean.Grind Classical PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Existence PlanarLJ.Extraction
noncomputable section
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

theorem axisBound (k : Nat) (x : R) (h : x ∈ axis k) :
    -natR k ≤ x ∧ x ≤ natR k := by
  induction k with
  | zero =>
    rw [axis] at h
    rw [List.mem_singleton.mp h]
    change -(0:R) ≤ 0 ∧ (0:R) ≤ 0
    grind
  | succ k ih =>
    have hp := natNonneg (R := R) (k+1)
    rw [axis] at h
    rcases List.mem_cons.mp h with he|h
    · grind
    rcases List.mem_cons.mp h with he|h
    · grind
    have := ih h
    rw [embedSucc]
    grind

theorem axisNodup (k : Nat) : (axis (R := R) k).Nodup := by
  induction k with
  | zero => simp [axis]
  | succ k ih =>
    have h1 := embedSucc (R := R) k
    have h2 := natPos (R := R) (by omega : 0 < k+1)
    rw [axis,List.nodup_cons,List.nodup_cons]
    refine ⟨?_,?_,ih⟩
    · intro h
      rcases List.mem_cons.mp h with h|h
      · grind
      have := axisBound k _ h
      grind
    · intro h
      have := axisBound k _ h
      grind

theorem latticeInj {b : R} (hb : 0 < b) {x y z w : R}
    (h : latticePoint b x y = latticePoint b z w) : x = z ∧ y = w := by
  simp only [latticePoint,Prod.mk.injEq] at h
  have hy : y = w := by
    have h1 := posCancel (a := y) (c := w) hb (by grind)
    have h2 := posCancel (a := w) (c := y) hb (by grind)
    grind
  rw [hy] at h
  exact ⟨by grind,hy⟩

theorem cartesianNodup {b : R} (hb : 0 < b) {X Y : List R} (hx : X.Nodup) (hy : Y.Nodup) :
    (X.flatMap fun x => Y.map (latticePoint b x)).Nodup := by
  induction X with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp hx
    rw [List.flatMap_cons,List.nodup_append]
    refine ⟨?_,ih ht,?_⟩
    · unfold List.Nodup
      rw [List.pairwise_map]
      exact List.Pairwise.imp (fun h he => h (latticeInj hb he).2) hy
    · intro u hu v hv he
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp hu
      obtain ⟨z,hz,h⟩ := List.mem_flatMap.mp hv
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp h
      exact hn ((latticeInj hb he).1.symm ▸ hz)

theorem splitRow {I J : Type} (l : List I) (f : I → J) (g : I → List J) :
    (l.flatMap (fun i => f i :: g i)).Perm (l.map f ++ l.flatMap g) := by
  induction l with
  | nil => exact List.Perm.refl []
  | cons x xs ih =>
    rw [List.flatMap_cons,List.map_cons,List.flatMap_cons,List.cons_append,List.cons_append]
    apply List.Perm.cons
    exact (List.Perm.append_left _ ih).trans (List.perm_append_comm_assoc _ _ _)

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem enumerateBox (b : R) (k : Nat) :
    ((axis k).flatMap fun x => (axis k).map (latticePoint b x)).Perm (latticeBox b k) := by
  induction k with
  | zero =>
    have h : latticePoint b 0 0 = origin := by
      unfold latticePoint origin
      rw [Field.div_eq_mul_inv]
      apply Prod.ext <;> simp only <;> grind
    simp only [axis,List.flatMap_cons,List.map_cons,List.map_nil,List.flatMap_nil,
      List.append_nil,h,latticeBox]
    exact List.Perm.refl _
  | succ k ih =>
    let t : R := natR (k+1)
    let rows := fun x => (axis (k+1)).map (latticePoint b x)
    have step : ((axis k).flatMap rows).Perm
        ((axis k).map (fun x => latticePoint b x t) ++
        ((axis k).map (fun x => latticePoint b x (-t)) ++ latticeBox b k)) := by
      change ((axis k).flatMap (fun x => latticePoint b x t :: latticePoint b x (-t) ::
        (axis k).map (latticePoint b x))).Perm _
      apply (splitRow _ (fun x => latticePoint b x t)
        (fun x => latticePoint b x (-t) :: (axis k).map (latticePoint b x))).trans
      apply List.Perm.append_left
      apply (splitRow _ (fun x => latticePoint b x (-t))
        (fun x => (axis k).map (latticePoint b x))).trans
      exact List.Perm.append_left _ ih
    rw [latticeBox,shell]
    simp only [List.append_assoc]
    change (rows t ++ (rows (-t) ++ (axis k).flatMap rows)).Perm _
    exact List.Perm.append_left _ (List.Perm.append_left _ step)

theorem latticeNodup {b : R} (hb : 0 < b) (k : Nat) : (latticeBox b k).Nodup :=
  (enumerateBox b k).nodup (cartesianNodup hb (axisNodup k) (axisNodup k))

theorem latticeSepBox {b : R} (hb : 0 < b) (h : 4*b*b = 3) (k : Nat) :
    Sep 1 (latticeBox b k) := by
  refine ⟨latticeNodup hb k,?_⟩
  intro x hx y hy he
  have hh := latticeSep h (boxLattice b k x hx) (boxLattice b k y hy) he
  grind

theorem squareRadius {ν : P R} (hu : unit ν) {l : R} {x : P R} (hx : inSquare ν l x) :
    norm2 x ≤ l*l := by
  have h : (dot x ν)^2 + (cross ν x)^2 = norm2 x := by
    have h0 : norm2 ν = 1 := hu
    have h1 := congrArg (fun z => z*norm2 x) h0
    unfold norm2 dot cross at *
    grind
  obtain ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩ := hx
  have hh := OrderedRing.mul_nonneg (by grind : 0 ≤ l+2*dot x ν) (by grind : 0 ≤ l-2*dot x ν)
  have hh' := OrderedRing.mul_nonneg (by grind : 0 ≤ l+2*cross ν x) (by grind : 0 ≤ l-2*cross ν x)
  have hp := OrderedRing.sq_nonneg (a := l)
  grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem distZero (x : P R) : d2 x origin = norm2 x := by
  unfold d2 norm2 dot csub origin
  simp only
  grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem distSymm (x y : P R) : d2 x y = d2 y x := by
  unfold d2 norm2 dot csub
  simp only
  grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem boxGrows (b : R) {i j : Nat} (h : i ≤ j) {x : P R}
    (hx : x ∈ latticeBox b i) : x ∈ latticeBox b j := by
  induction j with
  | zero => have he : i = 0 := by omega
            exact he ▸ hx
  | succ j ih =>
    by_cases he : i = j+1
    · exact he ▸ hx
    · rw [latticeBox]
      exact List.mem_append_right _ (ih (by omega))

theorem cutoffDisk {b : R} (hb : 4*b*b = 3) {x : P R} {k : Nat}
    (hk : 2*norm2 x < (natR k:R)^2) (h : latticeMember b x) : x ∈ latticeBox b k := by
  obtain ⟨m,hm⟩ := h
  induction m with
  | zero => exact boxGrows _ (Nat.zero_le _) hm
  | succ m ih =>
    by_cases he : m+1 ≤ k
    · exact boxGrows _ he hm
    rw [latticeBox] at hm
    rcases List.mem_append.mp hm with hs|hp
    · have hh := shellLower hb m x hs
      have ht := squareMono (natNonneg (R := R) k) (natOrder (by omega : k ≤ m+1))
      grind
    · exact ih hp

theorem frozenCell {root : R → R} (hr : RealField R root) {B : Bulk R} (hb : B.correct)
    {ν : P R} (hu : unit ν) {l : R} (hl : 0 < l) :
    ∃ X, admissibleCell B root ν l X ∧
      ∀ x, x ∈ X ↔ inSquare ν l x ∧ referenceSite B ν x := by
  obtain ⟨k,hk⟩ := hr.2.1 (2*l)
  let q := fun x => decide (inSquare ν l x ∧ dot x ν < 0)
  let X := (latticeBox B.b k).filter q
  have hs : ∀ x ∈ X, inSquare ν l x := by
    intro x hx
    have h := (List.mem_filter.mp hx).2
    exact (_root_.of_decide_eq_true h).1
  have href : ∀ x ∈ X, referenceSite B ν x := by
    intro x hx
    obtain ⟨hy,hz⟩ := List.mem_filter.mp hx
    exact ⟨⟨k,hy⟩,(_root_.of_decide_eq_true hz).2⟩
  have hn : X.Nodup := List.Nodup.sublist List.filter_sublist (latticeNodup hb.1 k)
  have hfill : ∀ x, inSquare ν l x → referenceSite B ν x → x ∈ X := by
    intro x hx hy
    have h1 := squareRadius hu hx
    have h2 := squareMono (by grind : 0 ≤ 2*l) (Preorder.le_of_lt hk)
    have h3 := OrderedRing.mul_pos hl hl
    have hh := cutoffDisk hb.2.1 (by grind : 2*norm2 x < (natR k:R)^2) hy.1
    exact List.mem_filter.mpr ⟨hh,decide_eq_true ⟨hx,hy.2⟩⟩
  refine ⟨X,⟨hn,hs,?_,?_⟩,?_⟩
  · intro x hx _
    exact ⟨href x,hfill x hx⟩
  · have hlat : ∀ x, (x ∈ X ∨ (referenceSite B ν x ∧ ¬inSquare ν l x)) → Lattice B.b x := by
      intro x h
      have h1 : referenceSite B ν x := h.elim (href x) (fun hh => hh.1)
      obtain ⟨j,hj⟩ := h1.1
      exact boxLattice B.b j _ hj
    intro x y hx hy hne
    have hd := latticeSep hb.2.1 (hlat x hx) (hlat y hy) hne
    grind
  · intro x
    exact ⟨fun h => ⟨hs x h,href x h⟩,fun h => hfill x h.1 h.2⟩

theorem referenceCell {root : R → R} (hr : RealField R root) {B : Bulk R} (hb : B.correct)
    {ν : P R} (hu : unit ν) {l : R} (hl : 0 < l) :
    ∃ X, admissibleCell B root ν l X := by
  obtain ⟨X,h,_⟩ := frozenCell hr hb hu hl
  exact ⟨X,h⟩

end
end PlanarLJ.Analysis
