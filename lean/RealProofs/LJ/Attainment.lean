import LJ.Compression
import LJ.Compact

/-!
Attainment for every finite number of particles. The diagonal terms are
excluded. To pass to the limit we keep α / (distance²)^3 as extra bounded
coordinates. The polynomial identity for these coordinates excludes
collisions without assigning finite energy to a collision.
-/
namespace PlanarLJ.Existence
open Std Lean.Grind Classical PlanarLJ.Model PlanarLJ.Box PlanarLJ.Compact
noncomputable section
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

structure State (B : Bulk R) (n : Nat) where
  x : Nat → P R
  inj : ∀ i ∈ List.range n, ∀ j ∈ List.range n, i ≠ j → x i ≠ x j
  inside : ∀ i ∈ List.range n, inBox B n (x i)

variable {B : Bulk R} {n : Nat}
abbrev pts (n : Nat) (x : Nat → P R) := (List.range n).map x

omit [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem indexAdmissible (x : Nat → P R)
    (hi : ∀ i ∈ List.range n, ∀ j ∈ List.range n, i ≠ j → x i ≠ x j) :
    admissible n (pts n x) := by
  refine ⟨?_,by simp only [pts,List.length_map,List.length_range]⟩
  unfold List.Nodup pts
  rw [List.pairwise_map]
  exact List.Pairwise.imp_of_mem (fun h1 h2 hne => hi _ h1 _ h2 hne) List.nodup_range

theorem coordsIncreasing {i j : Nat} (h : i < j) : (natR i:R) < natR j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [embedSucc]
    by_cases e : i = j
    · subst i
      grind
    · have hi := ih (by omega)
      grind

theorem anyAdmissible (n : Nat) : ∃ X : Config R, admissible n X := by
  let x : Nat → P R := fun k => (natR k,0)
  refine ⟨pts n x,indexAdmissible x ?_⟩
  intro i _ j _ hne he
  have hh : (natR i:R) = natR j := congrArg Prod.fst he
  by_cases h : i < j
  · have := coordsIncreasing (R := R) h
    grind
  · have := coordsIncreasing (R := R) (by omega : j < i)
    grind

theorem asState (hb : B.correct) {X : Config R} (hx : admissible n X) :
    ∃ s : State B n, energy B (pts n s.x) ≤ energy B X := by
  obtain ⟨Y,⟨hnd,hlen⟩,hY,he⟩ := compress B hb hx
  let x := fun i : Nat => (Y[i]?).getD origin
  have hv : ∀ i, ∀ h : i < Y.length, x i = Y[i] := by
    intro i h
    simp only [x,List.getElem?_eq_getElem h,Option.getD_some]
  have hid : pts n x = Y := by
    apply List.ext_getElem (by simp only [pts,List.length_map,List.length_range,hlen])
    intro i h1 h2
    simp only [pts,List.getElem_map,List.getElem_range]
    exact hv i h2
  have hi : ∀ i ∈ List.range n, ∀ j ∈ List.range n, i ≠ j → x i ≠ x j := by
    intro i hi j hj h
    have hi' : i < Y.length := by rw [hlen]; exact List.mem_range.mp hi
    have hj' : j < Y.length := by rw [hlen]; exact List.mem_range.mp hj
    rw [hv i hi',hv j hj']
    have hh := List.pairwise_iff_getElem.mp hnd
    by_cases hlt : i < j
    · exact hh i j hi' hj' hlt
    · exact Ne.symm (hh j i hj' hi' (by omega))
  have hu : ∀ i ∈ List.range n, inBox B n (x i) := by
    intro i hi
    apply hY
    rw [← hid]
    exact List.mem_map_of_mem hi
  exact ⟨⟨x,hi,hu⟩,by change energy B (pts n x) ≤ _; rw [hid]; exact he⟩

def coeff (B : Bulk R) (x y : P R) : R :=
  if x = y then 0 else alpha B / (d2 x y)^3

theorem coeffPos (hb : B.correct) (x y : P R) : 0 ≤ coeff B x y := by
  unfold coeff
  split
  · exact le_refl _
  · rename_i hn
    exact Preorder.le_of_lt (ratioPositive (alphaPositive B hb) (squarePos x y hn))

theorem coeffPoly (B : Bulk R) (x y : P R) (hne : x ≠ y) :
    (d2 x y)^3 * coeff B x y = alpha B := by
  rw [coeff,if_neg hne]
  exact divCancel _ _ (cubePos (squarePos x y hne))

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem pairCoeff (B : Bulk R) (x y : P R) :
    pair B x y = (coeff B x y)^2 - 2 * coeff B x y := by
  unfold pair lj coeff
  split <;> grind

theorem memberUpper {I : Type} (X : List I) (f : I → R) (l : R)
    (h : ∀ x ∈ X, l ≤ f x) (y : I) (hy : y ∈ X) :
    f y + (natR X.length - 1)*l ≤ vsum X f := by
  induction X with
  | nil => simp at hy
  | cons x xs ih =>
    have ht : ∀ z ∈ xs, l ≤ f z := fun z hz => h z (List.mem_cons_of_mem x hz)
    have hh := h x List.mem_cons_self
    change f y + (natR (xs.length+1)-1)*l ≤ f x + vsum xs f
    rw [embedSucc]
    cases List.mem_cons.mp hy with
    | inl he =>
      have := sumLower f l xs ht
      grind
    | inr hm =>
      have := ih ht hm
      grind

theorem coeffBound (B : Bulk R) (X : Config R) (x y : P R) (hx : x ∈ X) (hy : y ∈ X) :
    coeff B x y ≤ 2 * energy B X + (natR X.length)^2 + 2 := by
  have hr := memberUpper X (pair B x) (-1) (fun z _ => pairLower B x z) y hy
  have hh : ∀ z ∈ X, - (natR X.length:R) ≤ vsum X (pair B z) := by
    intro z _
    have := energyRowRaw B z X
    grind
  have he := memberUpper X (fun z => vsum X (pair B z)) (-natR X.length) hh x hx
  have hp := pairCoeff B x y
  have hs : 0 ≤ (2 * coeff B x y - 3)^2 := OrderedRing.sq_nonneg
  unfold energy
  rw [twiceHalf]
  grind

def pairs (n : Nat) : List (Nat × Nat) :=
  (List.range n).flatMap fun i => (List.range n).map (fun j => (i,j))

theorem inPairs (i j : Nat) :
    (i,j) ∈ pairs n ↔ i ∈ List.range n ∧ j ∈ List.range n := by
  simp [pairs]

def cost (s : State B n) : R := 2 * energy B (pts n s.x)

theorem boundNearMin (hb : B.correct) (s0 : State B n) (k : Nat × Nat) (hk : k ∈ pairs n) :
    (minimize s0 cost).ev (fun s => 0 ≤ coeff B (s.x k.1) (s.x k.2) ∧
        coeff B (s.x k.1) (s.x k.2) ≤ cost s0 + (natR n)^2 + 2) := by
  obtain ⟨i,j⟩ := k
  obtain ⟨hi,hj⟩ := (inPairs i j).mp hk
  refine ⟨s0,?_⟩
  intro s hs
  refine ⟨coeffPos hb _ _,?_⟩
  have h := coeffBound B (pts n s.x) _ _ (List.mem_map_of_mem hi) (List.mem_map_of_mem hj)
  have hlen : (pts n s.x).length = n := by simp [pts]
  rw [hlen] at h
  unfold cost at *
  simp only
  grind

structure Cluster (B : Bulk R) (n : Nat) (s0 : State B n) where
  G : Approach (State B n)
  fine : Finer G (minimize s0 cost)
  p : Nat → P R
  a : Nat × Nat → R
  axisX : ∀ i ∈ List.range n, Near G (fun s => (s.x i).1) (p i).1
  axisY : ∀ i ∈ List.range n, Near G (fun s => (s.x i).2) (p i).2
  coeffs : ∀ k ∈ pairs n, Near G (fun s => coeff B (s.x k.1) (s.x k.2)) (a k)

theorem takeCluster {root : R → R} (hr : RealField R root) (hb : B.correct) (s0 : State B n) :
    Nonempty (Cluster B n s0) := by
  let F := minimize s0 cost
  let l := List.range n
  let u := natR n * (alpha B+1)
  have bx : ∀ i ∈ l, F.ev (fun s => 0 ≤ (s.x i).1 ∧ (s.x i).1 ≤ u) :=
    fun i hi => F.mono F.top (fun s _ => ⟨(s.inside i hi).1,(s.inside i hi).2.1⟩)
  obtain ⟨G,hG,x,hx⟩ := finiteCluster (F := F) hr l (fun s i => (s.x i).1) bx
  have by' : ∀ i ∈ l, G.ev (fun s => 0 ≤ (s.x i).2 ∧ (s.x i).2 ≤ u) :=
    fun i hi => G.mono G.top (fun s _ => (s.inside i hi).2.2)
  obtain ⟨H,hH,y,hy⟩ := finiteCluster (F := G) hr l (fun s i => (s.x i).2) by'
  have hF : Finer H F := fun q h => hH q (hG q h)
  obtain ⟨K,hK,a,ha⟩ := finiteCluster (F := H) hr (pairs n)
    (fun s k => coeff B (s.x k.1) (s.x k.2))
    (fun k hk => hF _ (boundNearMin hb s0 k hk))
  exact ⟨⟨K,fun q h => hK q (hF q h),fun i => (x i,y i),a,
    fun i hi => refineNear (refineNear (hx i hi) hH) hK,
    fun i hi => refineNear (hy i hi) hK,ha⟩⟩

variable {s0 : State B n}

theorem distNear (c : Cluster B n s0) {i j : Nat} (hi : i ∈ List.range n)
    (hj : j ∈ List.range n) :
    Near c.G (fun s => d2 (s.x i) (s.x j)) (d2 (c.p i) (c.p j)) := by
  have hx := Compact.sub (c.axisX i hi) (c.axisX j hj)
  have hy := Compact.sub (c.axisY i hi) (c.axisY j hj)
  exact Compact.add (Compact.mul hx hx) (Compact.mul hy hy)

theorem noCollision (hb : B.correct) (c : Cluster B n s0) {i j : Nat}
    (hi : i ∈ List.range n) (hj : j ∈ List.range n) (hne : i ≠ j) :
    c.p i ≠ c.p j ∧ c.a (i,j) = coeff B (c.p i) (c.p j) := by
  have hd := distNear c hi hj
  have ha := c.coeffs (i,j) ((inPairs i j).mpr ⟨hi,hj⟩)
  have h := Compact.mul (Compact.mul (Compact.mul hd hd) hd) ha
  have he : d2 (c.p i) (c.p j) * d2 (c.p i) (c.p j) * d2 (c.p i) (c.p j) * c.a (i,j)
      = alpha B := by
    apply eq_limit h
    intro s
    have hc := coeffPoly B (s.x i) (s.x j) (s.inj i hi j hj hne)
    simp only
    grind
  have hp := alphaPositive B hb
  have hn : c.p i ≠ c.p j := by
    intro heq
    have hz : d2 (c.p i) (c.p j) = 0 := by
      rw [heq]
      unfold d2 norm2 dot csub
      simp only
      grind
    rw [hz] at he
    grind
  have hc := coeffPoly B _ _ hn
  have hl := cubePos (squarePos _ _ hn)
  have h1 := posCancel (a := c.a (i,j)) (c := coeff B (c.p i) (c.p j)) hl (by grind)
  have h2 := posCancel (a := coeff B (c.p i) (c.p j)) (c := c.a (i,j)) hl (by grind)
  exact ⟨hn,by grind⟩

theorem pairNear (hb : B.correct) (c : Cluster B n s0) {i j : Nat}
    (hi : i ∈ List.range n) (hj : j ∈ List.range n) :
    Near c.G (fun s => pair B (s.x i) (s.x j)) (pair B (c.p i) (c.p j)) := by
  by_cases h : i = j
  · subst j
    simp only [pair]
    exact fixed
  · have ha := c.coeffs (i,j) ((inPairs i j).mpr ⟨hi,hj⟩)
    rw [(noCollision hb c hi hj h).2] at ha
    have hp := Compact.sub (Compact.mul ha ha) (Compact.mul (fixed (a := (2:R))) ha)
    have hm : ∀ x y, pair B x y = coeff B x y * coeff B x y - 2 * coeff B x y := by
      intro x y
      rw [pairCoeff]
      grind
    simp only [hm]
    exact hp

theorem energyIndex (B : Bulk R) (n : Nat) (x : Nat → P R) :
    2 * energy B (pts n x) =
    vsum (List.range n) (fun i => vsum (List.range n) (fun j => pair B (x i) (x j))) := by
  unfold energy pts
  rw [twiceHalf]
  simp only [sumMap]

theorem costNear (hb : B.correct) (c : Cluster B n s0) :
    Near c.G cost (2 * energy B (pts n c.p)) := by
  have he : cost (B := B) (n := n) = fun s : State B n =>
      vsum (List.range n) (fun i => vsum (List.range n) (fun j => pair B (s.x i) (s.x j))) := by
    funext s
    exact energyIndex _ _ _
  rw [he,energyIndex]
  apply Compact.sum
  intro i hi
  apply Compact.sum
  intro j hj
  exact pairNear hb c hi hj

/-- Existence for the unrestricted finite problem, including n = 0. -/
theorem attained {root : R → R} (hr : RealField R root) (hb : B.correct) (n : Nat) :
    ∃ v : R, minimum B n v := by
  obtain ⟨X,hX⟩ := anyAdmissible (R := R) n
  obtain ⟨s0,_⟩ := asState hb hX
  obtain ⟨c⟩ := takeCluster hr hb s0
  have hinj : ∀ i ∈ List.range n, ∀ j ∈ List.range n, i ≠ j → c.p i ≠ c.p j :=
    fun i hi j hj hne => (noCollision hb c hi hj hne).1
  refine ⟨energy B (pts n c.p),⟨pts n c.p,indexAdmissible c.p hinj,rfl⟩,?_⟩
  intro Y hY
  obtain ⟨s,hs⟩ := asState hb hY
  have hc := minimalLimit c.fine (costNear hb c) s
  unfold cost at hc
  grind

theorem minimumSequence {root : R → R} (hr : RealField R root) (hb : B.correct) :
    ∃ F : Nat → R, ∀ n, minimum B n (F n) :=
  ⟨fun n => Classical.choose (attained hr hb n),
   fun n => Classical.choose_spec (attained hr hb n)⟩

end
end PlanarLJ.Existence
