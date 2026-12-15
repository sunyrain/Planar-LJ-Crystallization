import LJ.TwoBlocks

/-!
The fixed-window counterexample stated in the same plane, length units,
particle count and energy as Model. A strict Delaunay edge here is
witnessed by a circle with precisely two closest sites. Smallness is
tested by inscribed rectangles, so no Lebesgue measure axioms are needed.
-/
namespace PlanarLJ.Grid
open Std Lean.Grind Classical PlanarLJ.Model PlanarLJ.Box PlanarLJ.Window
noncomputable section
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem intVia {z : Int} (u v : Nat) (h : z = (u:Int)-v) :
    (intR z:R) = natR u - natR v := by
  have he : z.toNat + v = u + (-z).toNat := by omega
  have h' := congrArg (natR (K := R)) he
  rw [natAdd,natAdd] at h'
  unfold intR
  grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem intAdd (a b : Int) : (intR (a+b):R) = intR a + intR b := by
  rw [intVia (a.toNat+b.toNat) ((-a).toNat+(-b).toNat) (by omega : a+b = _), natAdd,natAdd]
  unfold intR
  grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem intSub (a b : Int) : (intR (a-b):R) = intR a - intR b := by
  rw [intVia (a.toNat+(-b).toNat) ((-a).toNat+b.toNat) (by omega : a-b = _), natAdd,natAdd]
  unfold intR
  grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem intMul (a b : Int) : (intR (a*b):R) = intR a * intR b := by
  have h1 : a = (a.toNat:Int)-(-a).toNat := by omega
  have h2 : b = (b.toNat:Int)-(-b).toNat := by omega
  have h3 : a*b = ((a.toNat*b.toNat+(-a).toNat*(-b).toNat:Nat):Int) -
      ((a.toNat*(-b).toNat+(-a).toNat*b.toNat:Nat):Int) := by
    calc
      a*b = ((a.toNat:Int)-(-a).toNat)*((b.toNat:Int)-(-b).toNat) :=
        Eq.trans (congrArg (fun x : Int => x*b) h1) (congrArg (fun y : Int => ((a.toNat:Int)-(-a).toNat)*y) h2)
      _ = _ := by simp only [Int.natCast_add,Int.natCast_mul]; grind
  rw [intVia _ _ h3]
  simp only [natAdd,natMul,intR]
  grind

theorem intStrict {a b : Int} (h : a < b) : (intR a:R) < intR b := by
  have h1 := Existence.coordsIncreasing (R := R)
    (by omega : a.toNat + (-b).toNat < b.toNat + (-a).toNat)
  rw [natAdd,natAdd] at h1
  unfold intR
  grind

theorem intSmallLe {a b : Int} (h : a ≤ b) : (intR a:R) ≤ intR b := by
  by_cases he : a = b
  · rw [he]; exact le_refl _
  exact Preorder.le_of_lt (intStrict (by omega))

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem intFour : (intR 4:R) = 4 := by
  change ((((0:R)+1)+1)+1)+1-0 = 4
  grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem intThree : (intR 3:R) = 3 := by
  change (((0:R)+1)+1)+1-0 = 3
  grind

theorem planeMetric {b : R} (hb : 4*b*b = 3) (a c : Point) :
    4*d2 (plane b a) (plane b c) = intR (d4 a c) := by
  simp only [d2,norm2,dot,csub,plane,d4,norm4,intAdd,intMul,intSub,intThree]
  have hh : (intR a.1:R)/2-intR c.1/2 + (intR a.1/2-intR c.1/2) = intR a.1-intR c.1 := by
    have := twiceHalf (intR a.1:R)
    have := twiceHalf (intR c.1:R)
    grind
  have h2 := congrArg (fun z => z*z) hh
  have h3 := congrArg (fun z => z*((intR a.2:R)-intR c.2)*((intR a.2:R)-intR c.2)) hb
  grind

theorem physicalSeparation {b : R} (hb : 4*b*b = 3) {m : Nat} {x y : Point}
    (hx : x ∈ blocks m) (hy : y ∈ blocks m) (hn : x ≠ y) :
    1 ≤ d2 (plane b x) (plane b y) := by
  have h := intSmallLe (R := R) (separated ((blocksSites _ _).mp hx) ((blocksSites _ _).mp hy) hn)
  rw [intFour,← planeMetric hb] at h
  grind

theorem validBlocks {b : R} (hb : 4*b*b = 3) (m : Nat) (hm : 0 < m) :
    admissible (2*(m*m)) (realBlocks b m) ∧
      ∀ x ∈ realBlocks b m, ∀ y ∈ realBlocks b m, x ≠ y → 1 ≤ d2 x y := by
  constructor
  · refine ⟨?_,by rw [realBlocks,List.length_map,blocksCount]⟩
    unfold realBlocks List.Nodup
    rw [List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ (blocksNodup m hm)
    intro x y hx hy hne he
    have h := physicalSeparation hb hx hy hne
    change plane b x = plane b y at he
    rw [he] at h
    unfold d2 norm2 dot csub at h
    simp only at h
    grind
  · intro x hx y hy hn
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hy
    exact physicalSeparation hb ha hc (fun he => hn (congrArg _ he))

def strictEdge (X : Config R) (a b : P R) : Prop :=
  a ∈ X ∧ b ∈ X ∧ a ≠ b ∧ ∃ q : P R,
    d2 a q = d2 b q ∧ ∀ x ∈ X, x ≠ a → x ≠ b → d2 a q < d2 x q

def inLongTube (X : Config R) (x : P R) : Prop :=
  ∃ a b, strictEdge X a b ∧ 131^2 < (100:R)^2 * d2 a b ∧
    ∃ t : R, 0 ≤ t ∧ t ≤ 1 ∧
      d2 x (a.1+t*(b.1-a.1),a.2+t*(b.2-a.2)) < 1

theorem facingEdge {b : R} (hb : 4*b*b = 3) (m k : Nat) (hk : k < m) :
    strictEdge (realBlocks b m) (plane b (p false m k 0)) (plane b (p true m k 0)) := by
  obtain ⟨h1,h2,hn,hd,hd',he⟩ := allEmpty m k hk
  have h3 := (blocksSites _ _).mpr h1
  have h4 := (blocksSites _ _).mpr h2
  refine ⟨List.mem_map_of_mem h3,List.mem_map_of_mem h4,?_,plane b (midpoint m k),?_,?_⟩
  · intro h
    have h5 := physicalSeparation hb h3 h4 hn
    rw [h] at h5
    unfold d2 norm2 dot csub at h5
    simp only at h5
    grind
  · have ha := planeMetric hb (p false m k 0) (midpoint m k)
    have hc := planeMetric hb (p true m k 0) (midpoint m k)
    rw [hd] at ha
    rw [hd'] at hc
    grind
  · intro x hx ha hc
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    have h : d4 (p false m k 0) (midpoint m k) < d4 y (midpoint m k) := by
      rw [hd]
      apply Classical.byContradiction
      intro hn'
      rcases he y ((blocksSites m y).mp hy) (by omega) with eq|eq
      · exact ha (congrArg _ eq)
      · exact hc (congrArg _ eq)
    have hh := intStrict (R := R) h
    rw [← planeMetric hb,← planeMetric hb] at hh
    grind

theorem locFacing (b : R) (m k : Nat) :
    plane b (p false m k 0) = (natR k,0) ∧ plane b (p true m k 0) = (natR k,2*b*natR m) := by
  have h0 : (natR 0:R) = 0 := rfl
  rw [planeLocation,planeLocation]
  simp only [loc,Bool.false_eq_true,↓reduceIte,Prod.mk.injEq,h0,Field.div_eq_mul_inv]
  grind

theorem horizontalSq {x : R} (h : -1 < x ∧ x < 1) : x*x < 1 := by
  have h1 := OrderedRing.mul_pos (by grind : 0 < 1-x) (by grind : 0 < 1+x)
  grind

theorem tubeInPlane {b : R} (hb : 4*b*b = 3) (m k : Nat) (hk : k < m) {u v : R}
    (h : insideTube m k u v) : inLongTube (realBlocks b m) (u/2,b*v) := by
  have he := facingEdge hb m k hk
  obtain ⟨he1,he2⟩ := locFacing b m k
  rw [he1,he2] at he
  have hm := natGe (R := R) (by omega : 0 < m)
  have ht0 : 0 < 2*(natR m:R) := by grind
  change 0 ≤ v ∧ v ≤ 2*natR m ∧ -2 < u-2*natR k ∧ u-2*natR k < 2 at h
  let t := v/(2*natR m)
  have htv : 2*natR m*t = v := divCancel _ _ ht0
  refine ⟨_,_,he,?_,t,?_,?_,?_⟩
  · have ht := squareMono (by grind : (0:R) ≤ 1) hm
    have hh := congrArg (fun z => z*(natR m:R)*natR m) hb
    unfold d2 norm2 dot csub
    simp only
    grind
  · apply posCancel ht0
    grind
  · apply posCancel ht0
    grind
  · have hh := twiceHalf u
    have hw := horizontalSq (by grind : -1 < u/2 - natR k ∧ u/2 - natR k < 1)
    have hy : b*v = 0+t*(2*b*natR m-0) := by
      have hh' := congrArg (fun z => b*z) htv
      grind
    have hx : (natR k:R)+t*(natR k-natR k) = natR k := by grind
    unfold d2 norm2 dot csub
    simp only [hx,← hy]
    grind

theorem coversPhysical {b : R} (hb : 4*b*b = 3) (m : Nat) {u v : R}
    (hu : 0 ≤ u) (hu' : u < 2*natR m) (hv : 0 ≤ v) (hv' : v < 2*natR m) :
    inLongTube (realBlocks b m) (u/2,b*v) := by
  obtain ⟨k,hk,_,_,h⟩ := rectangleCover m u v hu hu' hv hv'
  exact tubeInPlane hb m k hk h

theorem scalingBound (B : Bulk R) (hb : B.correct) (m : Nat) (x : P R)
    (hx : x ∈ realBlocks B.b m) :
    0 ≤ x.1 ∧ x.1 ≤ 3*natR m ∧ -3*natR m ≤ x.2 ∧ x.2 ≤ 3*natR m := by
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
  obtain ⟨h1,h2,h3,h4⟩ := boundedSites ((blocksSites m a).mp ha)
  have h0 : (intR 0:R) = 0 := by change (0:R)-0 = 0; grind
  have hn : intR (m:Int) = (natR m:R) := by
    have h := intVia (R := R) m 0 (by omega : (m:Int) = _)
    have hz : (natR 0:R) = 0 := rfl
    grind
  have hneg : intR (-(m:Int)) = -(natR m:R) := by
    have h := intVia (R := R) 0 m (by omega : -(m:Int) = _)
    have hz : (natR 0:R) = 0 := rfl
    grind
  have ha1 := intSmallLe (R := R) h1
  have ha2 := intStrict (R := R) h2
  have ha3 := intStrict (R := R) h3
  have ha4 := intStrict (R := R) h4
  rw [intMul,intThree,hn] at ha2 ha4
  rw [hneg] at ha3
  have hm := natNonneg (R := R) m
  have hbp := hb.1
  have hbq := hb.2.1
  have hbl : B.b ≤ 1 := by
    apply Classical.byContradiction
    intro hh
    have hc := squareMono (by grind : (0:R) ≤ 1) (by grind : 1 ≤ B.b)
    grind
  have hc := OrderedRing.mul_le_mul_of_nonneg_right hbl hm
  have hd := OrderedRing.mul_lt_mul_of_pos_left ha3 hbp
  have he := OrderedRing.mul_lt_mul_of_pos_left ha4 hbp
  have hf := twiceHalf (intR a.1:R)
  simp only [plane]
  grind

/-- Hypotheses on the sequence are checked using the same LJ energy
    as the main target. The bounds give cardinality 2m², scale 1/m
    up to a fixed factor, separation ≥ 1 and absolute excess O(m). -/
def surfaceOrder (B : Bulk R) (X : Nat → Config R) : Prop :=
  ∃ C : R, 0 < C ∧ ∀ m : Nat, 0 < m →
    admissible (2*(m*m)) (X m) ∧
    (∀ x ∈ X m, ∀ y ∈ X m, x ≠ y → 1 ≤ d2 x y) ∧
    (∀ x ∈ X m, 0 ≤ x.1 ∧ x.1 ≤ 3*natR m ∧ -3*natR m ≤ x.2 ∧ x.2 ≤ 3*natR m) ∧
    modR (energy B (X m) - natR (2*(m*m))*eStar B) ≤ C*natR m

theorem surfaceOrderBlocks (B : Bulk R) (hb : B.correct) : surfaceOrder B (realBlocks B.b) := by
  have ha := alphaPositive B hb
  have hs := OrderedRing.sq_nonneg (a := alpha B)
  refine ⟨boundC B,by unfold boundC faceCost; grind,?_⟩
  intro m hm
  obtain ⟨hn,hsep⟩ := validBlocks hb.2.1 m hm
  refine ⟨hn,hsep,scalingBound B hb m,?_⟩
  have h := twoBlockSurface B hb m hm
  unfold modR
  split <;> grind

/-- The universal all-edge negligibility rule is false, already for
    unit-radius neighborhoods of edges longer than 1.31. Content is
    tested in the fixed chart (u,v) ↦ (u/2,bv), with Jacobian b/2. -/
def allEdgeClaim (B : Bulk R) : Prop :=
  ∀ X : Nat → Config R, surfaceOrder B X →
    smallRectangles (R := R) (fun m u v => inLongTube (X m) (u/2,B.b*v))

theorem refuteAllEdges (B : Bulk R) (hb : B.correct) : ¬ allEdgeClaim B := by
  intro h
  have hs := h (realBlocks B.b) (surfaceOrderBlocks B hb)
  apply notSmall (R := R)
  intro d hd
  obtain ⟨M,hM⟩ := hs d hd
  refine ⟨M,?_⟩
  intro m hm a b ha hb' hcover
  apply hM m hm a b ha hb'
  intro u v hu hu' hv hv'
  obtain ⟨k,hk,_,_,hc⟩ := hcover u v hu hu' hv hv'
  exact tubeInPlane hb.2.1 m k hk hc

theorem explicitRefutation {root : R → R} (hr : RealField R root) :
    ∃ B : Bulk R, B.correct ∧ ¬allEdgeClaim B := by
  obtain ⟨B,hb⟩ := bulkExists hr
  exact ⟨B,hb,refuteAllEdges B hb⟩

end
end PlanarLJ.Grid
