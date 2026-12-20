import CapCover
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap

variable {B : Bulk ℝ} {F : ℕ → ℝ} {X : Config ℝ} {v : Pt} {N : ℕ}

private theorem total_nonneg {f : Pt → ℝ} (X : Config ℝ) (h : ∀ x ∈ X, 0 ≤ f x) :
    0 ≤ vsum X f := (sum_zero X).symm.le.trans (sumCompare X _ f h)

private theorem part_bound {W Z : Config ℝ} {f g : Pt → ℝ}
    (hp : X.Perm (W ++ Z)) (hn : ∀ x, 0 ≤ g x)
    (h : ∀ x ∈ W, f x ≤ g x) : vsum W f ≤ vsum X g := by
  rw [vsumPerm hp,appendSum]
  exact (sumCompare W f g h).trans (le_add_of_nonneg_right
    (total_nonneg Z (fun x _ => hn x)))

/-- A summable majorant for attractive interactions across a line.
Only the particles on the other side need to be separated here. -/
theorem row_cut (hb : B.correct) (hv : unit v) (x : Pt) {Z : Config ℝ}
    (hz : PlanarLJ.Analysis.Sep (1/2) Z) {u : ℝ} (hu : 0 < u)
    (hd : ∀ y ∈ Z, u ≤ dot x v - dot y v) :
    -vsum Z (pair B x) ≤ 1000000 / ((1+u)*(2+u)) := by
  apply (le_div_iff₀ (by positivity : 0 < (1+u)*(2+u))).mpr
  by_cases h : u < 1
  · have hrow := rowBound B hb x (s := 1/2) (A := 64 * alpha B)
      (by norm_num) (by ring) Z hz
    have h1 : -vsum Z (pair B x) ≤ 651 := by linarith only [hrow,alphaTwo hb]
    have h2 := mul_le_mul (show 1+u ≤ 2 by linarith) (show 2+u ≤ 3 by linarith)
      (by positivity) (by norm_num)
    exact (mul_le_mul h1 h2 (by positivity) (by norm_num)).trans (by norm_num)
  let n := ⌊u⌋₊
  have hn : 1 ≤ n := Nat.le_floor (by push_cast; linarith)
  have hlo : (n : ℝ) ≤ u := Nat.floor_le hu.le
  have hhi : u < (n : ℝ) + 1 := Nat.lt_floor_add_one u
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have ht := tailEstimate B hb x (s := 1/2) (by norm_num) n hn Z hz (by
    intro y hy
    rw [natR_real]
    have hxy := frame hv x y
    have hs := pow_le_pow_left₀ (by positivity : 0 ≤ (n : ℝ)*(1/2))
      (show (n : ℝ)*(1/2) ≤ dot x v - dot y v by linarith [hd y hy]) 2
    linarith only [hs,hxy,sq_nonneg (cross v x - cross v y)])
  rw [natR_real] at ht
  have hp := sumCompare Z (fun y => (-2) * coeff B x y) (pair B x) (by
    intro y _
    rw [pairCoeff]
    linarith only [sq_nonneg (coeff B x y)])
  rw [sum_mul] at hp
  have hc := total_nonneg (f := coeff B x) Z (fun y _ => coeffPos hb x y)
  have hden : (1+u)*(2+u) ≤ 12*(n : ℝ)^4 := by
    calc
      _ ≤ (3*(n : ℝ))*(4*n) := mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
      _ = 12*(n : ℝ)^2 := by ring
      _ ≤ _ := by gcongr <;> norm_num [hn]
  have hh := mul_le_mul (show -vsum Z (pair B x) ≤ 2 * vsum Z (coeff B x)
    by linarith only [hp]) hden (by positivity) (by positivity)
  linarith only [hh,ht,alphaTwo hb]

/-- At a site of height s above the base line, moving the cut from i
to i+1 spends at most the increment of this bounded potential. -/
def credit (s : ℝ) (i : ℕ) := 1 / (1 + max 0 (s - i))

private theorem credit_mono (s : ℝ) (i : ℕ) : credit s i ≤ credit s (i+1) := by
  unfold credit
  exact one_div_le_one_div_of_le (by positivity) (by gcongr; simp)

private theorem credit_diff {s : ℝ} {i : ℕ} (hs : (i : ℝ)+1 < s) :
    credit s (i+1) - credit s i = 1 / ((1+(s-i-1))*(2+(s-i-1))) := by
  unfold credit
  rw [Nat.cast_succ,max_eq_right (by linarith : 0 ≤ s-((i:ℝ)+1)),
    max_eq_right (by linarith : 0 ≤ s-(i:ℝ))]
  have hu : 0 < s-i-1 := by linarith
  have hu' : 0 < s-((i:ℝ)+1) := by linarith
  have hu'' : 0 < s-i := by linarith
  field_simp
  ring

def potential (X : Config ℝ) (v : Pt) (a : ℝ) (i : ℕ) :=
  vsum X (fun x => credit (dot x v - a) i)

def weight (X : Config ℝ) (v : Pt) (a : ℝ) :=
  vsum X (fun x => if a < dot x v then (1:ℝ) else 0)

theorem budget (X : Config ℝ) (v : Pt) (a : ℝ) (m : ℕ) :
    potential X v a m - potential X v a 0 ≤ weight X v a := by
  unfold weight potential
  rw [← sumSub]
  apply sumCompare
  intro x _
  unfold credit
  split
  · apply sub_le_iff_le_add.mpr
    exact (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
      (le_add_of_nonneg_right (le_max_left _ _))).trans (by
        rw [div_one]
        exact le_add_of_nonneg_right (by positivity))
  · rename_i h
    rw [max_eq_left (by linarith [Nat.cast_nonneg (α := ℝ) m] : dot x v - a - m ≤ 0),
      max_eq_left (by push_cast; linarith : dot x v - a - (↑(0:ℕ):ℝ) ≤ 0)]
    simp

private theorem piece (hb : B.correct) (hm : ∀ n, minimum B n (F n))
    (hx : admissible N X) (he : energy B X = F N)
    {W Z : Config ℝ} (hp : X.Perm (W ++ Z)) (hz : Z.Nodup) :
    delta B W ≤ upperC B * √(W.length : ℝ) - coupling B W Z := by
  have eq : N = Z.length + W.length := by
    rw [← hx.2,hp.length_eq,List.length_append,Nat.add_comm]
  have ha := additionExcess realField hb hm Z.length W.length
  rw [← eq,← he,energyPerm B hp,appendEnergy] at ha
  simp only [natR_real,eq,Nat.cast_add] at ha
  rw [delta,natR_real]
  linarith only [ha,(hm Z.length).2 Z ⟨hz,rfl⟩]

private theorem at_cut (hb : B.correct) (K : Comparison B Real.sqrt)
    (hm : ∀ n, minimum B n (F n)) (hx : admissible N X) (he : energy B X = F N)
    (hv : unit v) {p q : Pt} (hp : p ∈ X) (hq : q ∈ X) {a r : ℝ}
    (hl : dot p v ≤ a) (hr : 1 ≤ r) (hk : weight X v a ≤ r^2) (i : ℕ) :
    dot q v ≤ a + i + 1 + 8000000000000 * (upperC B * r +
      1000000 * (potential X v a (i+1) - potential X v a i)) := by
  obtain ⟨W,Z,hperm,hw,hz⟩ := PlanarLJ.Analysis.partition X
    (fun x => a + i + 1 < dot x v)
  have hs : PlanarLJ.Analysis.Sep (1/2) X := by
    refine ⟨hx.1,?_⟩
    intro x hx' y hy hne
    linarith only [separation82 realField hb (packingFrom11 realField packing_eleven)
      (hm N) hx he x hx' y hy hne]
  obtain ⟨hW,hZ,_⟩ := sepPart hs hperm
  have width := cut_width hb K (hm N) hx he hv hp hq (a := a + i + 1)
    (by linarith [Nat.cast_nonneg (α := ℝ) i]) hW.1 (by
      intro x h h'
      exact (List.mem_append.mp (hperm.mem_iff.mp h)).resolve_right (fun e => hz x e h'))
  have hw' : (W.length : ℝ) ≤ weight X v a := by
    unfold weight
    have h := part_bound (f := fun _ => (1:ℝ)) hperm
      (g := fun x => if a < dot x v then (1:ℝ) else 0)
      (by intro x; dsimp only; split <;> norm_num) (by
        intro x hx'
        dsimp only
        rw [if_pos (show a < dot x v by linarith [hw x hx',Nat.cast_nonneg (α := ℝ) i])])
    rwa [sumConst,natR_real,mul_one] at h
  have hu := mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr
    ⟨show 0 ≤ r by linarith,hw'.trans hk⟩) (positiveUpper hb).le
  have hc : -coupling B W Z ≤ 1000000 * (potential X v a (i+1) - potential X v a i) := by
    unfold potential coupling
    rw [← sumSub,← sum_mul,← neg_one_mul,← sum_mul]
    apply part_bound hperm
    · intro x
      exact mul_nonneg (by norm_num) (sub_nonneg.mpr (credit_mono _ _))
    intro x hx'
    have h := hw x hx'
    rw [neg_one_mul,credit_diff (by linarith : (i:ℝ)+1 < dot x v - a),← mul_div_assoc,mul_one]
    apply row_cut hb hv x hZ (by linarith)
    intro y hy
    linarith [hz y hy]
  linarith only [width,hu,hc,piece hb hm hx he hperm hZ.1]

def capC (B : Bulk ℝ) := 2 + 8000000000000 * (upperC B + 1000000)

theorem capC_pos (hb : B.correct) : 0 < capC B := by
  unfold capC
  linarith only [positiveUpper hb]

/-- Quantitative no-outlier estimate. Every protrusion above an occupied
half-plane of an exact ground state forces quadratically many particles
in the opposite open half-plane. -/
theorem cap_bound (hb : B.correct) (K : Comparison B Real.sqrt)
    (hm : ∀ n, minimum B n (F n)) (hx : admissible N X) (he : energy B X = F N)
    (hv : unit v) {p q : Pt} (hp : p ∈ X) (hq : q ∈ X) {a r : ℝ}
    (hl : dot p v ≤ a) (hr : 1 ≤ r) (hk : weight X v a ≤ r^2) :
    dot q v ≤ a + capC B * r := by
  let m := ⌈r⌉₊
  have hlo : r ≤ (m:ℝ) := Nat.le_ceil _
  have hhi : (m:ℝ) < r+1 := Nat.ceil_lt_add_one (by linarith)
  let L := dot q v - a - 2*r - 8000000000000*(upperC B*r)
  have step (j : ℕ) (hj : j ≤ m) :
      (j:ℝ)*L ≤ 8000000000000000000 * (potential X v a j - potential X v a 0) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have h := at_cut hb K hm hx he hv hp hq hl hr hk j
      have h' : (j:ℝ)+1 ≤ (m:ℝ) := by exact_mod_cast hj
      rw [Nat.cast_succ,add_mul,one_mul]
      have hj' := ih (by omega)
      unfold L at hj' ⊢
      linarith only [h,h',hj',hhi,hr]
  have hfinal : L ≤ 8000000000000000000 * r := by
    apply le_of_mul_le_mul_left _ (by linarith : (0:ℝ) < m)
    have t := mul_le_mul_of_nonneg_right hlo (by linarith : 0 ≤ r)
    linarith only [step m le_rfl,budget X v a m,hk,t]
  unfold L at hfinal
  unfold capC
  linarith only [hfinal]

/-- The count is literal, with a strict cut. This removes the auxiliary
choice of scale in cap_bound. -/
theorem quadratic_count (hb : B.correct) (K : Comparison B Real.sqrt)
    (hm : ∀ n, minimum B n (F n)) (hx : admissible N X) (he : energy B X = F N)
    (hv : unit v) {p q : Pt} (hp : p ∈ X) (hq : q ∈ X) {a : ℝ}
    (hl : dot p v ≤ a) (hu : a < dot q v) :
    ((dot q v - a) / capC B)^2 ≤
      ((X.filter (fun x => decide (a < dot x v))).length : ℝ) := by
  let Y := X.filter (fun x => decide (a < dot x v))
  have hn : (1 : ℝ) ≤ Y.length := by
    have hy : q ∈ Y := List.mem_filter.mpr ⟨hq,decide_eq_true hu⟩
    exact_mod_cast (show 1 ≤ Y.length from List.length_pos_of_mem hy)
  have eq : weight X v a = (Y.length : ℝ) := by
    have h := sumFiltered X (fun _ => (1:ℝ)) (fun x => a < dot x v)
    rw [sumConst,natR_real,mul_one] at h
    simpa only [weight,Y] using h
  have hs : 1 ≤ √(Y.length : ℝ) := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by rw [one_pow]; exact hn)
  have hc := cap_bound hb K hm hx he hv hp hq hl hs
    (by rw [eq, Real.sq_sqrt (by positivity)])
  have hle : (dot q v - a) / capC B ≤ √(Y.length : ℝ) := by
    apply (div_le_iff₀ (capC_pos hb)).mpr
    linarith only [hc]
  exact (Real.le_sqrt (div_nonneg (sub_nonneg.mpr hu.le) (capC_pos hb).le)
    (by positivity)).mp hle

end PlanarLJ.Cap
