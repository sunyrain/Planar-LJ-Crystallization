import CapProof

noncomputable section
namespace PlanarLJ.Cap.Flux

/- Base-2^256 digits reserve the top bit as a guard. Three exponents
below 20, 12, and 16 fit in 3840 slots. -/
def half : ℕ := 2^255
def base : ℕ := 2^256
def ceiling : ℕ := 3840
def mask (n : ℕ) := half * ((base^n-1)/(base-1))

theorem base_pos : 0 < base := by decide +kernel

theorem half_lt : half < base := by decide +kernel

def digit (n i : ℕ) := (n / base^i) % base

theorem mask_succ (n : ℕ) : mask (n+1) = half + base * mask n := by
  have h (j : ℕ) : base^(j+1)-1 = (base-1)+base*(base^j-1) := by
    rw [pow_succ',Nat.mul_sub,mul_one]
    have := Nat.le_mul_of_pos_right base (pow_pos base_pos j)
    have := base_pos
    omega
  have hd : base-1 ∣ base^n-1 := by
    induction n with
    | zero => simp
    | succ i ih => rw [h]; exact dvd_add dvd_rfl (dvd_mul_of_dvd_right ih _)
  obtain ⟨q,hq⟩ := hd
  rw [mask,mask,h,hq,show base-1+base*((base-1)*q) = (base-1)*(1+base*q) by ring,
    Nat.mul_div_cancel_left _ (by decide +kernel),Nat.mul_div_cancel_left _ (by decide +kernel)]
  ring

theorem mask_digit {i n : ℕ} (hi : i < n) : digit (mask n) i = half := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [mask_succ,digit]
    cases i with
    | zero => rw [pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt half_lt]
    | succ i =>
      rw [pow_succ',← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ base_pos,
        Nat.div_eq_of_lt half_lt,zero_add]
      exact ih (by omega)

theorem high_iff (n i : ℕ) : n.testBit (255+256*i) = true ↔ half ≤ digit n i := by
  rw [Nat.testBit_add,pow_mul,Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_iff,
    ← Nat.mod_mul_right_div_self]
  change (n / base^i % (half * 2)) / half = 1 ↔ half ≤ digit n i
  rw [show half * 2 = base by decide +kernel]
  have hh := Nat.mod_lt (n / base^i) base_pos
  unfold digit
  rw [show base = 2^256 from rfl] at hh ⊢
  unfold half
  norm_num at hh ⊢
  omega

theorem small_digit {s n : ℕ} (h : s &&& mask n = 0) {i : ℕ} (hi : i < n) :
    digit s i < half := by
  by_contra! he
  have ht := congrArg (fun m : ℕ => m.testBit (255+256*i)) h
  have hm := (high_iff (mask n) i).mpr (mask_digit hi).ge
  simp only [Nat.testBit_and,(high_iff s i).mpr he,hm,Bool.and_self,Nat.zero_testBit,
    Bool.true_eq_false] at ht

/-- If the difference has no guard bits and the subtrahend is small in
each slot, adding them back causes no carries. -/
theorem digit_order {p q s n : ℕ} (he : p = q+s) (hd : s &&& mask n = 0)
    (hq : ∀ j, digit q j < half) {i : ℕ} (hi : i < n) : digit q i ≤ digit p i := by
  have ha (j : ℕ) (hj : j < n) : digit q j + digit s j < base :=
    (Nat.add_lt_add (hq j) (small_digit hd hj)).trans_eq (by decide +kernel)
  unfold digit at ha
  have h : p/base^i = q/base^i+s/base^i := by
    induction i with
    | zero => simpa only [pow_zero,Nat.div_one] using he
    | succ j ih =>
      rw [pow_succ,← Nat.div_div_eq_div_mul,ih (by omega),Nat.add_div base_pos,
        if_neg (ha j (by omega)).not_ge,add_zero,Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul]
  unfold digit
  rw [h,Nat.add_mod,Nat.mod_eq_of_lt (ha i hi)]
  exact Nat.le_add_right _ _

structure Deg where
  x : ℕ
  y : ℕ
  z : ℕ
  e : ℕ

def Deg.add (a b : Deg) : Deg := ⟨a.x+b.x,a.y+b.y,a.z+b.z,a.e+b.e⟩
def Deg.gap (a b : Deg) : Deg := ⟨b.x-a.x,b.y-a.y,b.z-a.z,b.e-a.e⟩
def Deg.times (a : Deg) (k : ℕ) : Deg := ⟨a.x*k,a.y*k,a.z*k,a.e*k⟩
def Deg.fits (a : Deg) := a.x < 20 ∧ a.y < 12 ∧ a.z < 16

def Deg.code (a : Deg) : ℕ := a.x + 20*a.y + 240*a.z
def Deg.covers (d i : Deg) := i.x ≤ d.x ∧ i.y ≤ d.y ∧ i.z ≤ d.z
def Deg.read (n : ℕ) : Deg := ⟨n%20,n/20%12,n/240,0⟩

/-- Witness lists represent monomials with multiplicity. They occur
only in the proof of soundness, never in the numerical check. -/
abbrev Word := List Deg

def Covers (d : Deg) (l : Word) := ∀ i ∈ l, d.covers i

def pack (l : Word) := (l.map fun i => base^i.code).sum
def count (l : Word) (j : ℕ) := (l.map fun i => if i.code = j then 1 else 0).sum
def upper (l : Word) (j : ℕ) :=
  (l.map fun i => if j ≤ i.code then base^(i.code-j) else 0).sum

theorem count_le (l : Word) (j : ℕ) : count l j ≤ l.length := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih =>
    simp only [count,List.map_cons,List.sum_cons,List.length_cons] at ih ⊢
    split <;> omega

theorem upper_step (l : Word) (j : ℕ) :
    upper l j = count l j + base * upper l (j+1) := by
  induction l with
  | nil => simp [upper,count]
  | cons a l ih =>
    have he : (if j ≤ a.code then base^(a.code-j) else 0) =
        (if a.code = j then 1 else 0) +
          base * (if j+1 ≤ a.code then base^(a.code-(j+1)) else 0) := by
      rcases lt_trichotomy a.code j with h|h|h
      · rw [if_neg (by omega),if_neg h.ne,if_neg (by omega),mul_zero,add_zero]
      · rw [h,if_pos le_rfl,if_pos rfl,if_neg (by omega),Nat.sub_self,pow_zero,mul_zero,
          add_zero]
      rw [if_pos h.le,if_neg h.ne',if_pos (show j+1 ≤ a.code from h),zero_add,
        show a.code-j = (a.code-(j+1))+1 by omega,pow_succ']
    change (if j ≤ a.code then base^(a.code-j) else 0) + upper l j =
      ((if a.code = j then 1 else 0) + count l j) +
        base * ((if j+1 ≤ a.code then base^(a.code-(j+1)) else 0) + upper l (j+1))
    rw [he,ih]
    ring

theorem pack_digit {l : Word} (hl : l.length < base) (j : ℕ) :
    digit (pack l) j = count l j := by
  have ht : pack l / base^j = upper l j := by
    induction j with
    | zero => simp [pack,upper]
    | succ j ih =>
      rw [pow_succ,← Nat.div_div_eq_div_mul,ih,upper_step,
        Nat.add_mul_div_left _ _ base_pos,Nat.div_eq_of_lt ((count_le l j).trans_lt hl),zero_add]
  rw [digit,ht,upper_step,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ((count_le l j).trans_lt hl)]

structure Point where
  x : ℝ
  y : ℝ
  z : ℝ

def Point.box (u : Point) :=
  u.x ∈ Set.Icc (0:ℝ) 1 ∧ u.y ∈ Set.Icc (0:ℝ) 1 ∧ u.z ∈ Set.Icc (0:ℝ) 1

def basis (d : Deg) (u : Point) (i : Deg) :=
  u.x^i.x*(1-u.x)^(d.x-i.x) * (u.y^i.y*(1-u.y)^(d.y-i.y)) *
    (u.z^i.z*(1-u.z)^(d.z-i.z))

def value (d : Deg) (u : Point) (l : Word) := (l.map (basis d u)).sum

theorem value_by_count {l : Word} {d : Deg} (hd : d.fits) (hl : Covers d l)
    (u : Point) :
    value d u l = ∑ j ∈ Finset.range ceiling, (count l j:ℝ) * basis d u (Deg.read j) := by
  induction l with
  | nil => simp [value,count]
  | cons a l ih =>
    have ha := hl a List.mem_cons_self
    have hk : a.code < ceiling := by
      unfold Deg.fits at hd
      unfold Deg.covers at ha
      unfold Deg.code ceiling
      omega
    have hr : basis d u (Deg.read a.code) = basis d u a := by
      have he : Deg.read a.code = ⟨a.x,a.y,a.z,0⟩ := by
        unfold Deg.fits at hd
        unfold Deg.covers at ha
        unfold Deg.read Deg.code
        congr 1 <;> omega
      rw [he]
      rfl
    have hc : Covers d l := fun i hi => hl i (List.mem_cons_of_mem a hi)
    have he (j : ℕ) : (count (a::l) j:ℝ) =
        (if a.code = j then 1 else 0) + (count l j : ℝ) := by simp [count]
    change basis d u a + value d u l = _
    simp_rw [he,add_mul,ite_mul,one_mul,zero_mul]
    rw [Finset.sum_add_distrib,Finset.sum_ite_eq_of_mem _ _ _ (Finset.mem_range.mpr hk),hr,ih hc]

theorem value_mono {l m : Word} {d : Deg} {u : Point} (hd : d.fits) (hu : u.box)
    (hl : Covers d l) (hm : Covers d m) (he : ∀ j < ceiling, count l j ≤ count m j) :
    value d u l ≤ value d u m := by
  rw [value_by_count hd hl,value_by_count hd hm]
  apply Finset.sum_le_sum
  intro j hj
  apply mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (he j (Finset.mem_range.mp hj)))
  obtain ⟨⟨hx,hx'⟩,⟨hy,hy'⟩,⟨hz,hz'⟩⟩ := hu
  have h := sub_nonneg.mpr hx'
  have h' := sub_nonneg.mpr hy'
  have h'' := sub_nonneg.mpr hz'
  unfold basis
  positivity

def product (l m : Word) := l.flatMap fun i => m.map (i.add)

theorem product_len (l m : Word) : (product l m).length = l.length * m.length := by
  induction l with
  | nil => simp [product]
  | cons i l ih =>
    simp only [product,List.flatMap_cons,List.length_append,List.length_map,List.length_cons] at ih ⊢
    rw [ih,add_mul,one_mul,add_comm]

theorem product_sum {R : Type} [Semiring R] (l m : Word) (f g h : Deg → R)
    (e : ∀ i ∈ l, ∀ j ∈ m, h (i.add j) = f i * g j) :
    ((product l m).map h).sum = (l.map f).sum * (m.map g).sum := by
  induction l with
  | nil => simp [product]
  | cons i l ih =>
    have hh (j : Deg) (hj : j ∈ m) := e i List.mem_cons_self j hj
    have ht : ((m.map i.add).map h).sum = f i * (m.map g).sum := by
      clear e ih
      induction m with
      | nil => simp
      | cons j m ih =>
        simp only [List.map_cons,List.sum_cons,mul_add]
        rw [hh j List.mem_cons_self,ih (fun k h => hh k (List.mem_cons_of_mem j h))]
    rw [show product (i::l) m = m.map i.add ++ product l m from rfl,List.map_append,
      List.sum_append,ht,ih (fun k hk => e k (List.mem_cons_of_mem i hk)),List.map_cons,
      List.sum_cons,add_mul]

theorem pack_prod (l m : Word) : pack (product l m) = pack l * pack m := by
  apply product_sum
  intro i _ j _
  change base^(i.add j).code = base^i.code * base^j.code
  rw [← pow_add,show (i.add j).code = i.code+j.code by simp only [Deg.code, Deg.add]; ring]

variable {d e : Deg} {l m : Word}

theorem Covers.prod (hl : Covers d l) (hm : Covers e m) :
    Covers (d.add e) (product l m) := by
  intro k hk
  obtain ⟨i,hi,hk'⟩ := List.mem_flatMap.mp hk
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hk'
  obtain ⟨hx,hy,hz⟩ := hl i hi
  obtain ⟨hx',hy',hz'⟩ := hm j hj
  exact ⟨Nat.add_le_add hx hx',Nat.add_le_add hy hy',Nat.add_le_add hz hz'⟩

theorem Covers.append (hl : Covers d l) (hm : Covers d m) : Covers d (l++m) := by
  intro i hi
  exact (List.mem_append.mp hi).elim (hl i) (hm i)

theorem value_prod (hl : Covers d l) (hm : Covers e m) (u : Point) :
    value (d.add e) u (product l m) = value d u l * value e u m := by
  apply product_sum
  intro i hi j hj
  obtain ⟨hx,hy,hz⟩ := hl i hi
  obtain ⟨hx',hy',hz'⟩ := hm j hj
  simp only [basis,Deg.add,show d.x+e.x-(i.x+j.x) = d.x-i.x+(e.x-j.x) by omega,
    show d.y+e.y-(i.y+j.y) = d.y-i.y+(e.y-j.y) by omega,
    show d.z+e.z-(i.z+j.z) = d.z-i.z+(e.z-j.z) by omega,pow_add]
  ring

theorem pack_append (l m : Word) : pack (l++m) = pack l + pack m := by
  simp [pack]

theorem value_append (d : Deg) (u : Point) (l m : Word) :
    value d u (l++m) = value d u l + value d u m := by
  simp [value]

end PlanarLJ.Cap.Flux
