import LJ.Bulk
import LJ.Selection

/-!
Section 3.2, fixed observation windows. The global energy estimate is
not part of the integer model. The last theorems give a localized
replacement using only near-unit bonds, under the counting estimate (5).
-/
namespace PlanarLJ.Window

theorem parity {m : Nat} {x : Point} (h : site m x) :
    ∃ u : Int, x.1 - x.2 = 2*u := by
  obtain ⟨a,i,j,_,_,rfl⟩ := h
  cases a with
  | false => exact ⟨(i:Int)+j,by simp [p]; omega⟩
  | true => exact ⟨(i:Int)-m,by simp [p]; omega⟩

theorem intSmall (a : Int) (hs : a*a < 4) : -1 ≤ a ∧ a ≤ 1 := by
  have hp : 0 ≤ a*a-4*a+4 := by
    have := psq (a-2)
    grind
  have hn : 0 ≤ a*a+4*a+4 := by
    have := psq (a+2)
    grind
  omega

theorem separated {m : Nat} {x y : Point} (hx : site m x) (hy : site m y)
    (hne : x ≠ y) : 4 ≤ d4 x y := by
  obtain ⟨u,hu⟩ := parity hx
  obtain ⟨v,hv⟩ := parity hy
  let a := x.1-y.1
  let b := x.2-y.2
  have hpar : a - b = 2 * (u-v) := by unfold a b; omega
  change 4 ≤ a*a + 3*(b*b)
  apply Classical.byContradiction
  intro hn
  have ha := psq a
  have hb := psq b
  have h1 := intSmall a (by omega)
  have h2 := intSmall b (by omega)
  have h3 : (a = 0 ∧ b = 0) ∨ (a ≠ 0 ∧ b ≠ 0) := by omega
  cases h3 with
  | inl h =>
    apply hne
    unfold a b at h
    exact Prod.ext (by omega) (by omega)
  | inr h =>
    have ha' := psq_pos a h.1
    have hb' := psq_pos b h.2
    omega

theorem boundedSites {m : Nat} {x : Point} (h : site m x) :
    0 ≤ x.1 ∧ x.1 < 3 * (m:Int) ∧ -(m:Int) < x.2 ∧ x.2 < 3 * (m:Int) := by
  obtain ⟨side,i,j,hi,hj,rfl⟩ := h
  cases side <;> simp [p] <;> omega

def blockRow (m : Nat) (s : Bool) (i : Nat) := (List.range m).map (p s m i)
def block (m : Nat) (s : Bool) := (List.range m).flatMap (blockRow m s)
def blocks (m : Nat) := block m false ++ block m true

theorem blockCount (m : Nat) (s : Bool) : (block m s).length = m*m := by
  have aux : ∀ l : List Nat, (l.flatMap (blockRow m s)).length = l.length*m := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_cons,Nat.succ_mul]
      simp only [blockRow,List.length_map,List.length_range]
      omega
  rw [block,aux,List.length_range]

theorem blocksCount (m : Nat) : (blocks m).length = 2*(m*m) := by
  rw [blocks,List.length_append,blockCount,blockCount]
  omega

theorem blocksSites (m : Nat) (x : Point) : x ∈ blocks m ↔ site m x := by
  simp only [blocks,block,blockRow,List.mem_append,List.mem_flatMap,List.mem_map,List.mem_range]
  constructor
  · rintro (⟨i,hi,j,hj,he⟩|⟨i,hi,j,hj,he⟩)
    · exact ⟨false,i,j,hi,hj,he.symm⟩
    · exact ⟨true,i,j,hi,hj,he.symm⟩
  · rintro ⟨s,i,j,hi,hj,he⟩
    cases s
    · exact Or.inl ⟨i,hi,j,hj,he.symm⟩
    · exact Or.inr ⟨i,hi,j,hj,he.symm⟩

theorem rowNodup (s : Bool) (m i : Nat) (hm : 0 < m) : (blockRow m s i).Nodup := by
  unfold blockRow List.Nodup
  rw [List.pairwise_map]
  exact List.Pairwise.imp (fun {j k} h he => h (injectiveSites m i j i k hm s s he).2.2)
    List.nodup_range

theorem blockNodup (s : Bool) (m : Nat) (hm : 0 < m) : (block m s).Nodup := by
  have aux : ∀ l : List Nat, l.Nodup → (l.flatMap (blockRow m s)).Nodup := by
    intro l
    induction l with
    | nil => simp
    | cons i l ih =>
      intro h
      obtain ⟨h1,h2⟩ := List.nodup_cons.mp h
      rw [List.flatMap_cons]
      unfold List.Nodup
      rw [List.pairwise_append]
      refine ⟨rowNodup s m i hm,ih h2,?_⟩
      intro x hx y hy he
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨k,hk,hyk⟩ := List.mem_flatMap.mp hy
      obtain ⟨t,_,rfl⟩ := List.mem_map.mp hyk
      have hik := (injectiveSites m i j k t hm s s he).2.1
      exact h1 (hik.symm ▸ hk)
  exact aux _ List.nodup_range

theorem blocksNodup (m : Nat) (hm : 0 < m) : (blocks m).Nodup := by
  unfold blocks List.Nodup
  rw [List.pairwise_append]
  refine ⟨blockNodup false m hm,blockNodup true m hm,?_⟩
  intro x hx y hy he
  obtain ⟨i,_,h⟩ := List.mem_flatMap.mp hx
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
  obtain ⟨k,_,h'⟩ := List.mem_flatMap.mp hy
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp h'
  have := (injectiveSites m i j k t hm false true he).1
  cases this

open Std Lean.Grind Classical PlanarLJ.Model
noncomputable section
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

-- Size, noncollision, linear box size and strict empty disks alone cannot
-- force all fixed-width edge neighborhoods to have negligible content.
def boundedSeparated (X : Nat → List Point) : Prop :=
  ∀ m : Nat, 0 < m → (X m).Nodup ∧ (X m).length = 2*(m*m) ∧
    (∀ x ∈ X m, 0 ≤ x.1 ∧ x.1 < 3 * (m:Int) ∧ -(m:Int) < x.2 ∧ x.2 < 3 * (m:Int)) ∧
    ∀ x ∈ X m, ∀ y ∈ X m, x ≠ y → 4 ≤ d4 x y

def diameterTubes (X : List Point) (m : Nat) (u v : R) : Prop :=
  ∃ k : Nat, k < m ∧
    let a := p false m k 0
    let b := p true m k 0
    a ∈ X ∧ b ∈ X ∧ a ≠ b ∧
    d4 a (midpoint m k) = 3*((m:Int)*m) ∧
    d4 b (midpoint m k) = 3*((m:Int)*m) ∧
    (∀ x ∈ X, d4 x (midpoint m k) ≤ 3*((m:Int)*m) → x = a ∨ x = b) ∧
    10000 * d4 a b > 4*131^2 ∧ insideTube m k u v

theorem geometricCounterexample :
    ∃ X : Nat → List Point, boundedSeparated X ∧
      ¬smallRectangles (R := R) (fun m => diameterTubes (X m) m) := by
  refine ⟨blocks,?_,?_⟩
  · intro m hm
    refine ⟨blocksNodup m hm,blocksCount m,fun x hx => boundedSites ((blocksSites m x).mp hx),?_⟩
    intro x hx y hy hne
    exact separated ((blocksSites m x).mp hx) ((blocksSites m y).mp hy) hne
  · intro h
    apply notSmall (R := R)
    intro d hd
    obtain ⟨M,hM⟩ := h d hd
    refine ⟨M,?_⟩
    intro m hm a b ha hb hcover
    apply hM m hm a b ha hb
    intro u v hu hu' hv hv'
    obtain ⟨k,hk,⟨h1,h2,h3,h4,h5,h6⟩,h7,h8⟩ := hcover u v hu hu' hv hv'
    exact ⟨k,hk,(blocksSites m _).mpr h1,(blocksSites m _).mpr h2,h3,h4,h5,
      fun x hx => h6 x ((blocksSites m _).mp hx),h7,h8⟩

-- A fixed-radius tube of a near-unit edge fits in an enlarged disk
-- about one endpoint. The hypothesis on a point of the segment is
-- deliberately expressed using a scalar parameter.
def inSegmentTube (a b x : P R) (r : R) : Prop :=
  ∃ t : R, 0 ≤ t ∧ t ≤ 1 ∧ d2 x
    (a.1+t*(b.1-a.1),a.2+t*(b.2-a.2)) ≤ r*r

theorem triangleSq (x y z : P R) :
    d2 x z ≤ 2*d2 x y + 2*d2 y z := by
  have h1 : 0 ≤ (x.1-2*y.1+z.1)^2 := OrderedRing.sq_nonneg
  have h2 : 0 ≤ (x.2-2*y.2+z.2)^2 := OrderedRing.sq_nonneg
  unfold d2 norm2 dot csub
  simp only
  grind

theorem tubeAtEndpoint {a b x : P R} {r : R} (he : bond a b) (hx : inSegmentTube a b x r) :
    d2 x a ≤ 2*r*r + 4 := by
  obtain ⟨t,ht,h1,hd⟩ := hx
  let y := (a.1+t*(b.1-a.1),a.2+t*(b.2-a.2))
  have h2 : d2 y a = (t*t)*d2 a b := by
    unfold y d2 norm2 dot csub
    simp only
    grind
  have ht' := OrderedRing.mul_le_mul_of_nonneg_right h1 ht
  have hd' : 0 ≤ d2 a b := by unfold bond at he; grind
  have h3 := OrderedRing.mul_le_mul_of_nonneg_right (by grind : t*t ≤ 1) hd'
  have h4 := triangleSq x y a
  change d2 x y ≤ r*r at hd
  unfold bond at he
  grind

-- The errors are length minus 1, with one entry for each bond in I.
-- No errors for arbitrary long Delaunay edges are included.
def strained (tau : R) (L : List R) : List R :=
  L.filter fun e => decide (tau*tau ≤ e*e)

theorem strainCount (tau : R) (L : List R) :
    (tau*tau) * natR (strained tau L).length ≤ vsum L (fun e => e*e) := by
  induction L with
  | nil =>
    change tau*tau*0 ≤ 0
    grind
  | cons e es ih =>
    have hs : 0 ≤ e^2 := OrderedRing.sq_nonneg
    change tau*tau * natR (strained tau (e::es)).length ≤ e*e + vsum es (fun z => z*z)
    by_cases h : tau*tau ≤ e*e
    · have he : strained tau (e::es) = e :: strained tau es := by simp [strained,h]
      rw [he,List.length_cons,embedSucc]
      grind
    · have he : strained tau (e::es) = strained tau es := by simp [strained,h]
      rw [he]
      grind

theorem markedBound (tau : R) (ht : tau*tau ≤ 1) (L : List R)
    {k C delta : R} (hk : 0 ≤ k)
    (h5 : k + vsum L (fun e => e*e) ≤ C*delta) :
    tau*tau * (k + 2 * natR (strained tau L).length) ≤ 2*C*delta := by
  have h := strainCount tau L
  have h1 := OrderedRing.mul_le_mul_of_nonneg_right ht hk
  grind

theorem correctedEstimate (tau : R) (ht : tau*tau ≤ 1) (L : List R)
    {k C delta D r eps area : R}
    (hk : 0 ≤ k) (hc : 0 ≤ C) (hr : 0 ≤ r) (he : 0 ≤ eps)
    (h5 : k + vsum L (fun e => e*e) ≤ C*delta) (hs : eps*delta ≤ D)
    (hcover : area ≤ r*eps*eps*(k + 2*natR (strained tau L).length)) :
    tau*tau*area ≤ r*(2*C)*D*eps := by
  have h := markedBound tau ht L hk h5
  have h2 := OrderedRing.mul_le_mul_of_nonneg_left hcover
    (by have hh : 0 ≤ tau^2 := OrderedRing.sq_nonneg; grind : 0 ≤ tau*tau)
  exact Selection.vertexCover (C := 2*C) (by grind) he hr h hs (by grind)

theorem correctedVanishes {area eps : Nat → R} {tau H : R}
    (ht : 0 < tau) (hH : 0 ≤ H) (ha : ∀ n, 0 ≤ area n)
    (he : limit eps 0) (hb : ∀ n, tau*tau*area n ≤ H*eps n) :
    limit area 0 := by
  intro d hd
  have ht2 := OrderedRing.mul_pos ht ht
  have hp := OrderedRing.mul_pos ht2 hd
  have hH' : 0 < H+1 := by grind
  let t := tau*tau*d/(H+1)
  have ht' : (H+1)*t = tau*tau*d := divCancel _ _ hH'
  have hpos : 0 < t := by
    apply Classical.byContradiction
    intro hn
    have hh := OrderedRing.mul_le_mul_of_nonneg_left (by grind : t ≤ 0) (Preorder.le_of_lt hH')
    grind
  obtain ⟨N,hN⟩ := he t hpos
  refine ⟨N,?_⟩
  intro n hn
  have h1 := Localization.close_upper (hN n hn)
  have h2 := OrderedRing.mul_le_mul_of_nonneg_left (by grind : eps n ≤ t) hH
  have h3 := hb n
  have h4 := ha n
  have hu : area n < d := by
    apply Classical.byContradiction
    intro hz
    have hh := OrderedRing.mul_le_mul_of_nonneg_left (by grind : d ≤ area n) (Preorder.le_of_lt ht2)
    grind
  unfold close modR
  split <;> grind

end
end PlanarLJ.Window
