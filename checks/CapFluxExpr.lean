import CapFluxBits

noncomputable section
namespace PlanarLJ.Cap.Flux

/-- Kronecker encoding, total degree in each variable, decimal precision,
and an upper bound on every unsigned coefficient. -/
structure Raw where
  d : Deg
  val : ℤ
  mass : ℕ

namespace Raw

def valid (a : Raw) := decide
  (a.d.x < 20 ∧ a.d.y < 12 ∧ a.d.z < 16 ∧
  0 ≤ a.val ∧ a.mass < half ∧ (a.val.toNat &&& mask ceiling) = 0)

def numeral (n e : ℕ) : Raw := ⟨⟨0,0,0,e⟩,n,n⟩
def X : Raw := ⟨⟨1,0,0,0⟩,base,1⟩
def Y : Raw := ⟨⟨0,1,0,0⟩,↑(base^20),1⟩
def Z : Raw := ⟨⟨0,0,1,0⟩,↑(base^240),1⟩

def mul (a b : Raw) : Raw := ⟨a.d.add b.d,a.val*b.val,a.mass*b.mass⟩
def power (a : Raw) (n : ℕ) : Raw := ⟨a.d.times n,a.val^n,a.mass^n⟩
def neg (a : Raw) : Raw := ⟨a.d,-a.val,a.mass⟩

/-- Degree elevation multiplies by powers of x+(1−x), and similarly
in the other coordinates. A decimal shift preserves the represented value. -/
def pad (d : Deg) : Raw :=
  ⟨d,↑((base+1)^d.x * (base^20+1)^d.y * (base^240+1)^d.z * 10^d.e : ℕ),
    2^d.x * 2^d.y * 2^d.z * 10^d.e⟩

def add (a b : Raw) : Raw :=
  let u := a.mul (pad (a.d.gap b.d))
  let v := b.mul (pad (b.d.gap a.d))
  ⟨u.d,u.val+v.val,u.mass+v.mass⟩

/-- The two words represent the positive and negative monomials before
cancellation. Their lengths account for every occurrence. -/
def Holds (a : Raw) (u : Point) (r : ℝ) : Prop :=
  ∃ l m : Word, Covers a.d l ∧ Covers a.d m ∧
    a.val = (pack l:ℤ) - pack m ∧ a.mass = l.length + m.length ∧
    value a.d u l - value a.d u m = r * (10:ℝ)^a.d.e

variable {a b : Raw} {u : Point} {r s : ℝ}

theorem Holds.nonneg (ha : a.Holds u r) (hc : a.valid = true) (hu : u.box) :
    0 ≤ r := by
  obtain ⟨l,m,hl,hm,hv,hn,he⟩ := ha
  obtain ⟨hx,hy,hz,hs,ht,hg⟩ := of_decide_eq_true hc
  have hq : m.length < half := by omega
  have hp : l.length < base := by have := half_lt; omega
  have hq' : m.length < base := hq.trans half_lt
  have hd (i : ℕ) : digit (pack m) i < half := by
    rw [pack_digit hq']
    exact (count_le m i).trans_lt hq
  have hv' : pack l = pack m + a.val.toNat := by omega
  have hc' (i : ℕ) (hi : i < ceiling) : count m i ≤ count l i := by
    rw [← pack_digit hp,← pack_digit hq']
    exact digit_order hv' hg hd hi
  have ht' := sub_nonneg.mpr (value_mono ⟨hx,hy,hz⟩ hu hm hl hc')
  rw [he] at ht'
  exact nonneg_of_mul_nonneg_left ht' (by positivity)

theorem Holds.neg (ha : a.Holds u r) : a.neg.Holds u (-r) := by
  obtain ⟨l,m,hl,hm,hv,hn,he⟩ := ha
  refine ⟨m,l,hm,hl,?_,?_,?_⟩
  · simp [Raw.neg,hv]
  · simp [Raw.neg,hn,Nat.add_comm]
  · simp only [Raw.neg,neg_mul,← he,neg_sub]

theorem Holds.mul (ha : a.Holds u r) (hb : b.Holds u s) :
    (a.mul b).Holds u (r*s) := by
  obtain ⟨l,m,hl,hm,hv,hn,he⟩ := ha
  obtain ⟨p,q,hp,hq,hv',hn',he'⟩ := hb
  refine ⟨product l p ++ product m q,product l q ++ product m p,
    (hl.prod hp).append (hm.prod hq),(hl.prod hq).append (hm.prod hp),?_,?_,?_⟩
  · simp only [Raw.mul,hv,hv',pack_append,pack_prod,Nat.cast_add,Nat.cast_mul]
    ring
  · simp only [Raw.mul,hn,hn',List.length_append,product_len]
    ring
  · simp only [Raw.mul,value_append,value_prod hl hp,value_prod hl hq,value_prod hm hp,
      value_prod hm hq]
    calc
      _ = (value a.d u l - value a.d u m) * (value b.d u p - value b.d u q) := by ring
      _ = _ := by rw [he,he',show (a.d.add b.d).e = a.d.e+b.d.e from rfl,pow_add]; ring

theorem holds_numeral (u : Point) (n e : ℕ) : (numeral n e).Holds u (n/10^e) := by
  refine ⟨List.replicate n ⟨0,0,0,0⟩,[],?_,?_,?_,?_,?_⟩
  · intro i hi
    obtain ⟨_,rfl⟩ := List.mem_replicate.mp hi
    simp [Deg.covers,numeral]
  · simp [Covers]
  · simp [numeral,pack,Deg.code,List.sum_replicate]
  · simp [numeral]
  · simp [numeral,value,basis,List.sum_replicate,
      div_mul_cancel₀ _ (show (10:ℝ)^e ≠ 0 by positivity)]

theorem Holds.power (ha : a.Holds u r) (n : ℕ) : (a.power n).Holds u (r^n) := by
  induction n with
  | zero =>
    rw [show a.power 0 = numeral 1 0 by simp [Raw.power,numeral,Deg.times],pow_zero]
    simpa only [Nat.cast_one,pow_zero,div_one] using holds_numeral u 1 0
  | succ n ih =>
    rw [show a.power (n+1) = (a.power n).mul a by
      simp [Raw.power,Raw.mul,Deg.times,Deg.add,mul_add,pow_succ],pow_succ]
    exact ih.mul ha

theorem holds_X (u : Point) : X.Holds u u.x := by
  refine ⟨[X.d],[],?_,?_,?_,?_,?_⟩ <;>
    simp [Covers,Deg.covers,X,pack,Deg.code,value,basis]

theorem unit_X (u : Point) : (pad X.d).Holds u 1 := by
  refine ⟨[X.d,⟨0,0,0,0⟩],[],?_,?_,?_,?_,?_⟩ <;>
    simp [Covers,Deg.covers,X,pad,pack,Deg.code,value,basis]

theorem holds_Y (u : Point) : Y.Holds u u.y := by
  refine ⟨[Y.d],[],?_,?_,?_,?_,?_⟩ <;>
    simp [Covers,Deg.covers,Y,pack,Deg.code,value,basis]

theorem unit_Y (u : Point) : (pad Y.d).Holds u 1 := by
  refine ⟨[Y.d,⟨0,0,0,0⟩],[],?_,?_,?_,?_,?_⟩ <;>
    simp [Covers,Deg.covers,Y,pad,pack,Deg.code,value,basis]

theorem holds_Z (u : Point) : Z.Holds u u.z := by
  refine ⟨[Z.d],[],?_,?_,?_,?_,?_⟩ <;>
    simp [Covers,Deg.covers,Z,pack,Deg.code,value,basis]

theorem unit_Z (u : Point) : (pad Z.d).Holds u 1 := by
  refine ⟨[Z.d,⟨0,0,0,0⟩],[],?_,?_,?_,?_,?_⟩ <;>
    simp [Covers,Deg.covers,Z,pad,pack,Deg.code,value,basis]

theorem holds_pad (u : Point) (d : Deg) : (pad d).Holds u 1 := by
  have he : pad d = ((((pad X.d).power d.x).mul ((pad Y.d).power d.y)).mul
      ((pad Z.d).power d.z)).mul (numeral (10^d.e) d.e) := by
    simp [pad,X,Y,Z,power,mul,Deg.times,Deg.add,numeral]
  rw [he]
  have ht : (numeral (10^d.e) d.e).Holds u 1 := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat,div_self (show (10:ℝ)^d.e ≠ 0 by positivity)]
      using holds_numeral u (10^d.e) d.e
  simpa only [one_pow,one_mul] using
    ((((unit_X u).power d.x).mul ((unit_Y u).power d.y)).mul ((unit_Z u).power d.z)).mul ht

theorem Holds.merge (ha : a.Holds u r) (hb : b.Holds u s) (hd : b.d = a.d) :
    Holds ⟨a.d,a.val+b.val,a.mass+b.mass⟩ u (r+s) := by
  obtain ⟨l,m,hl,hm,hv,hn,he⟩ := ha
  obtain ⟨p,q,hp,hq,hv',hn',he'⟩ := hb
  rw [hd] at hp hq he'
  refine ⟨l++p,m++q,hl.append hp,hm.append hq,?_,?_,?_⟩
  · simp only [hv,hv',pack_append,Nat.cast_add]
    ring
  · simp only [hn,hn',List.length_append]
    ring
  · simp only [value_append,add_mul,← he,← he']
    ring

theorem Holds.add (ha : a.Holds u r) (hb : b.Holds u s) :
    (a.add b).Holds u (r+s) := by
  have hd : (b.mul (pad (b.d.gap a.d))).d = (a.mul (pad (a.d.gap b.d))).d := by
    simp only [Raw.mul,pad,Deg.add,Deg.gap]
    congr 1 <;> omega
  simpa only [mul_one] using
    (ha.mul (holds_pad u (a.d.gap b.d))).merge (hb.mul (holds_pad u (b.d.gap a.d))) hd

end Raw

/-- A polynomial carried together with the correctness of its encoding.
Only the first field is reduced for a coefficient check. -/
structure Expr where
  raw : Raw
  eval : Point → ℝ
  ok : ∀ u, raw.Holds u (eval u)

namespace Expr

def valid (a : Expr) := a.raw.valid

theorem nonneg {a : Expr} (h : a.valid = true) {u : Point} (hu : u.box) : 0 ≤ a.eval u :=
  (a.ok u).nonneg h hu

def numeral (n e : ℕ) : Expr := ⟨Raw.numeral n e,fun _ => n/10^e,fun u => Raw.holds_numeral u n e⟩
def X : Expr := ⟨Raw.X,Point.x,Raw.holds_X⟩
def Y : Expr := ⟨Raw.Y,Point.y,Raw.holds_Y⟩
def Z : Expr := ⟨Raw.Z,Point.z,Raw.holds_Z⟩

instance (n : ℕ) : OfNat Expr n where
  ofNat := ⟨Raw.numeral n 0,fun _ => n,fun u => by simpa using Raw.holds_numeral u n 0⟩

instance : Add Expr where
  add a b := ⟨a.raw.add b.raw,fun u => a.eval u+b.eval u,fun u => (a.ok u).add (b.ok u)⟩

instance : Mul Expr where
  mul a b := ⟨a.raw.mul b.raw,fun u => a.eval u*b.eval u,fun u => (a.ok u).mul (b.ok u)⟩

instance : Neg Expr where
  neg a := ⟨a.raw.neg,fun u => -a.eval u,fun u => (a.ok u).neg⟩

instance : Sub Expr where
  sub a b := ⟨a.raw.add b.raw.neg,fun u => a.eval u-b.eval u,
    fun u => by simpa only [sub_eq_add_neg] using (a.ok u).add (b.ok u).neg⟩

instance : Pow Expr ℕ where
  pow a n := ⟨a.raw.power n,fun u => (a.eval u)^n,fun u => (a.ok u).power n⟩

variable (a b : Expr) (u : Point)

@[simp]
theorem eval_numeral (n e : ℕ) : (numeral n e).eval u = n/10^e := rfl
@[simp]
theorem eval_X : X.eval u = u.x := rfl
@[simp]
theorem eval_Y : Y.eval u = u.y := rfl
@[simp]
theorem eval_Z : Z.eval u = u.z := rfl
@[simp]
theorem eval_nat (n : ℕ) : (ofNat(n) : Expr).eval u = (n:ℝ) := rfl
@[simp]
theorem eval_add : (a+b).eval u = a.eval u+b.eval u := rfl
@[simp]
theorem eval_mul : (a*b).eval u = a.eval u*b.eval u := rfl
@[simp]
theorem eval_neg : (-a).eval u = -a.eval u := rfl
@[simp]
theorem eval_sub : (a-b).eval u = a.eval u-b.eval u := rfl
@[simp]
theorem eval_pow (n : ℕ) : (a^n).eval u = (a.eval u)^n := rfl
@[simp]
theorem eval_ite (p : Prop) [Decidable p] :
    (if p then a else b).eval u = if p then a.eval u else b.eval u := by
  split <;> rfl

end Expr

end PlanarLJ.Cap.Flux
