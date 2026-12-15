import LJ.Tail
import LJ.Block

/-!
An m by m lattice block has a surface-order energy error. The discrete
convolution in each coordinate is an exact sum of centered intervals.
-/
namespace PlanarLJ.Grid
open Std Lean.Grind Classical PlanarLJ.Model PlanarLJ.Box PlanarLJ.Localization
noncomputable section
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

theorem addLast (m : Nat) (f : Nat → R) :
    vsum (List.range (m+1)) f = vsum (List.range m) f + f m := by
  rw [List.range_succ,appendSum]
  have h : vsum [m] f = f m + 0 := rfl
  grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem sumConst {I : Type} (xs : List I) (c : R) :
    vsum xs (fun _ => c) = natR xs.length*c := by
  induction xs with
  | nil => change (0:R) = 0*c; grind
  | cons x xs ih =>
    change c + vsum xs (fun _ => c) = natR (xs.length+1)*c
    rw [embedSucc]
    grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem axisIdentity (m : Nat) (f : R → R) :
    vsum (List.range m) (fun i => f (natR m-natR i)) +
    vsum (List.range m) (fun i => f (natR i-natR m)) + f 0 = vsum (axis m) f := by
  induction m with
  | zero => change 0 + 0 + f 0 = f 0 + 0; grind
  | succ m ih =>
    have front : ∀ g : Nat → R, vsum (List.range (m+1)) g =
        g 0 + vsum (List.range m) (fun i => g (i+1)) := by
      intro g
      rw [List.range_succ_eq_map]
      change g 0 + vsum ((List.range m).map Nat.succ) g = _
      rw [sumMap]
    have he : ∀ a b : R, (a+1)-(b+1) = a-b := by intro a b; grind
    have hz : (natR 0:R) = 0 := rfl
    have hh : vsum (axis (m+1)) f = f (natR (m+1)) + (f (-natR (m+1)) + vsum (axis m) f) := rfl
    rw [front,front,hh]
    simp only [embedSucc,he,hz]
    have h1 : (natR m:R)+1-0 = natR m+1 := by grind
    have h2 : 0-((natR m:R)+1) = -(natR m+1) := by grind
    rw [h1,h2]
    grind

def conv (m : Nat) (f : R → R) :=
  vsum (List.range m) fun i => vsum (List.range m) fun j => f (natR i-natR j)

theorem convIdentity (m : Nat) (f : R → R) :
    conv m f = vsum (List.range m) (fun i => vsum (axis i) f) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    unfold conv at *
    simp only [addLast,sum_add]
    have h := axisIdentity m f
    have h0 : (natR m:R) - natR m = 0 := by grind
    rw [h0]
    grind

def squareSum (m : Nat) (h : R → R → R) :=
  vsum (List.range m) (fun i => vsum (List.range m) fun j =>
    vsum (List.range m) fun k => vsum (List.range m) fun l =>
      h (natR i-natR k) (natR j-natR l))

theorem squareIdentity (m : Nat) (h : R → R → R) :
    squareSum m h = vsum (List.range m) fun i => vsum (List.range m) (rect h i) := by
  have he : squareSum m h = conv m (fun x => conv m (h x)) := by
    unfold squareSum conv
    apply congrArg (vsum (List.range m))
    funext i
    exact sum_switch _ _ (fun j k => vsum (List.range m) fun l =>
      h (natR i-natR k) (natR j-natR l))
  rw [he,convIdentity]
  simp only [convIdentity]
  apply congrArg (vsum (List.range m))
  funext i
  exact sum_switch _ _ (fun x j => vsum (axis j) (h x))

theorem sumSub {I : Type} (l : List I) (f g : I → R) :
    vsum l (fun i => f i - g i) = vsum l f - vsum l g := by
  induction l with
  | nil => change (0:R) = 0-0; grind
  | cons x xs ih =>
    change f x-g x+vsum xs (fun i => f i-g i) = f x+vsum xs f - (g x+vsum xs g)
    grind

theorem blockPower {b z : R} (hb : 4*b*b = 3) {q : Nat} (hq : q = 3 ∨ q = 6)
    (hz : limit (Zsum b q) z) (m : Nat) :
    (natR m)^2*z-3072*natR m ≤ squareSum m (power b q) ∧
      squareSum m (power b q) ≤ (natR m)^2*z := by
  rw [squareIdentity]
  let l := List.range m
  have ht : l.length = m := List.length_range
  have hn : 0 ≤ (natR m:R) := by
    cases m with
    | zero => exact le_refl _
    | succ k => have := geOne (R := R) k; grind
  have h1 : vsum l (fun i => vsum l (fun j => z-(err i+err j))) ≤
      vsum l (fun i => vsum l (rect (power b q) i)) :=
    sumCompare _ _ _ (fun i _ => sumCompare _ _ _ (fun j _ => (rectInterval hb hq hz i j).1))
  have h2 : vsum l (fun i => vsum l (rect (power b q) i)) ≤
      vsum l (fun _ => vsum l (fun _ => z)) :=
    sumCompare _ _ _ (fun i _ => sumCompare _ _ _ (fun j _ => (rectInterval hb hq hz i j).2))
  simp only [sumSub,sum_add,sumConst,sum_mul,ht] at h1 h2
  have hh : vsum l (err (R := R)) ≤ 1536 := errTotal m
  have hu := OrderedRing.mul_le_mul_of_nonneg_left hh hn
  change (natR m)^2*z-3072*natR m ≤ vsum l (fun i => vsum l (rect (power b q) i)) ∧
    vsum l (fun i => vsum l (rect (power b q) i)) ≤ _
  grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem natAdd (m n : Nat) : (natR (m+n):R) = natR m + natR n := by
  induction n with
  | zero => change (natR m:R) = natR m + 0; grind
  | succ n ih => rw [Nat.add_succ,embedSucc (m+n),embedSucc n,ih]; grind

theorem natNonneg (m : Nat) : 0 ≤ (natR m:R) := by
  cases m with
  | zero => exact le_refl _
  | succ m => have := geOne (R := R) m; grind

def intR (a : Int) : R := natR a.toNat - natR (-a).toNat

def plane (b : R) (p : Window.Point) : P R := (intR p.1 / 2,b * intR p.2)

def loc (b : R) (m : Nat) (side : Bool) (i j : Nat) : P R :=
  (natR i + natR j / 2, if side then b*(2*natR m+natR j) else -(b*natR j))

theorem planeLocation (b : R) (m : Nat) (s : Bool) (i j : Nat) :
    plane b (Window.p s m i j) = loc b m s i j := by
  have ht : ∀ n : Nat, (intR (2*(n:Int)+j):R) = 2*natR n + natR j := by
    intro n
    have h1 : (2*(n:Int)+j).toNat = n+n+j := by omega
    have h2 : (-(2*(n:Int)+j)).toNat = 0 := by omega
    rw [intR,h1,h2,natAdd,natAdd]
    have h0 : (natR 0:R) = 0 := rfl
    grind
  have h3 : (intR (-(j:Int)):R) = -natR j := by
    rw [intR,show (-(j:Int)).toNat = 0 by omega,show (- -(j:Int)).toNat = j by omega]
    have h0 : (natR 0:R) = 0 := rfl
    grind
  apply Prod.ext
  · change (intR (2*(i:Int)+j):R)/2 = natR i+natR j/2
    rw [ht]
    have ha := twiceHalf (2*(natR i:R)+natR j)
    have hb := twiceHalf (natR j:R)
    grind
  · cases s <;> simp only [plane,Window.p,loc,Bool.false_eq_true,↓reduceIte,ht,h3] <;> grind

theorem difference (b : R) (m : Nat) (s : Bool) (i j k l : Nat) :
    let x := loc b m s i j
    let y := loc b m s k l
    let p := latticePoint b (natR i - natR k) (natR j - natR l)
    d2 x y = norm2 p ∧ (x = y ↔ p = origin) := by
  have ht : (natR j:R)/2 - natR l/2 = (natR j-natR l)/2 := by
    have h1 := twiceHalf (natR j:R)
    have h2 := twiceHalf (natR l:R)
    have h3 := twiceHalf ((natR j:R)-natR l)
    grind
  have h1 : (natR i:R)+natR j/2-(natR k+natR l/2) = natR i-natR k+(natR j-natR l)/2 := by grind
  cases s <;> simp only [d2,norm2,dot,csub,loc,latticePoint,origin,Prod.mk.injEq,
    Bool.false_eq_true,↓reduceIte,h1] <;> grind

theorem reciprocalSquare {s a : R} (hs : 0 < s) :
    lj a s = a^2*(1/s^6) - 2*a*(1/s^3) := by
  have h := cubePos hs
  have h6 : 0 < s^6 := by have := OrderedRing.mul_pos h h; grind
  have h1 := divCancel a _ h
  have h2 := divCancel 1 _ h6
  have h3 := divCancel 1 _ h
  have hh := congrArg (fun z => z*z) h1
  have he1 : (a/s^3)^2 = a^2 * (1/s^6) := by
    have hp := congrArg (fun z => a^2*z) h2
    have he : s^6 * (a/s^3)^2 = s^6 * (a^2*(1/s^6)) := by grind
    have hm := posCancel (a := (a/s^3)^2) (c := a^2 * (1/s^6)) h6 (by grind)
    have hn := posCancel (c := (a/s^3)^2) (a := a^2 * (1/s^6)) h6 (by grind)
    grind
  unfold lj
  simp only [Field.div_eq_mul_inv] at he1 ⊢
  grind

theorem locationPair (B : Bulk R) (m : Nat) (s : Bool) (i j k l : Nat) :
    pair B (loc B.b m s i j) (loc B.b m s k l) =
    (alpha B)^2 * power B.b 6 (natR i - natR k) (natR j - natR l) -
    (2*alpha B) * power B.b 3 (natR i - natR k) (natR j - natR l) := by
  obtain ⟨hd,he⟩ := difference B.b m s i j k l
  by_cases h : loc B.b m s i j = loc B.b m s k l
  · simp only [pair,power,zterm,if_pos h,if_pos (he.mp h)]
    grind
  · have hp := squarePos _ _ h
    have hn := mt he.mpr h
    simp only [pair,power,zterm,if_neg h,if_neg hn]
    rw [reciprocalSquare hp,hd]

theorem sumFlat {I J : Type} (l : List I) (g : I → List J) (f : J → R) :
    vsum (l.flatMap g) f = vsum l (fun i => vsum (g i) f) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.flatMap_cons,appendSum,ih]
    rfl

def realBlock (b : R) (m : Nat) (s : Bool) := (Window.block m s).map (plane b)
def realBlocks (b : R) (m : Nat) := (Window.blocks m).map (plane b)

theorem blockIndex (b : R) (m : Nat) (s : Bool) (f : P R → R) :
    vsum (realBlock b m s) f = vsum (List.range m) (fun i =>
       vsum (List.range m) (fun j => f (loc b m s i j))) := by
  simp only [realBlock,Window.block,Window.blockRow,sumMap,sumFlat,planeLocation]

theorem blockEq (B : Bulk R) (m : Nat) (s : Bool) :
    2 * energy B (realBlock B.b m s) =
      (alpha B)^2 * squareSum m (power B.b 6) - (2*alpha B) * squareSum m (power B.b 3) := by
  unfold energy squareSum
  rw [twiceHalf]
  simp only [blockIndex,locationPair,sumSub,sum_mul]

theorem bulkValue (B : Bulk R) (hb : B.correct) :
    (alpha B)^2*B.z12 - 2*alpha B*B.z6 = 2*eStar B := by
  have hz := hb.2.2.2.1
  have h1 : B.z12 * alpha B = B.z6 := divCancel _ _ hz
  have h2 := congrArg (fun t => t*alpha B) h1
  have h3 := congrArg (fun t => t*B.z6) h1
  have h4 := latticeSquare B (alpha B) hz
  rw [h1] at h4
  have hp := posCancel (a := B.z12 * alpha B ^ 2 - 2 * B.z6 * alpha B - 2 * eStar B)
    (c := 0) hz (by rw [h4]; grind)
  have hn := posCancel (c := B.z12 * alpha B ^ 2 - 2 * B.z6 * alpha B - 2 * eStar B)
    (a := 0) hz (by rw [h4]; grind)
  grind

def faceCost (B : Bulk R) := 3072*((alpha B)^2 + 2*alpha B)

theorem blockSurface (B : Bulk R) (hb : B.correct) (m : Nat) (s : Bool) :
    let d := 2*energy B (realBlock B.b m s) - 2*(natR m)^2*eStar B
    (-(faceCost B*natR m) ≤ d ∧ d ≤ faceCost B*natR m) := by
  have ha := alphaPositive B hb
  have hx := OrderedRing.sq_nonneg (a := alpha B)
  have hm := natNonneg (R := R) m
  obtain ⟨hl,hu⟩ := blockPower hb.2.1 (Or.inl rfl) hb.2.2.2.2.1 m
  obtain ⟨hl',hu'⟩ := blockPower hb.2.1 (Or.inr rfl) hb.2.2.2.2.2 m
  have h1 := OrderedRing.mul_le_mul_of_nonneg_left hl (by grind : 0 ≤ 2*alpha B)
  have h2 := OrderedRing.mul_le_mul_of_nonneg_left hu (by grind : 0 ≤ 2*alpha B)
  have h3 := OrderedRing.mul_le_mul_of_nonneg_left hl' hx
  have h4 := OrderedRing.mul_le_mul_of_nonneg_left hu' hx
  have h5 := congrArg (fun z => (natR m:R)^2*z) (bulkValue B hb)
  have h6 := OrderedRing.mul_nonneg hm hx
  have h7 := OrderedRing.mul_nonneg hm (Preorder.le_of_lt ha)
  have he := blockEq B m s
  unfold faceCost
  grind

end
end PlanarLJ.Grid
