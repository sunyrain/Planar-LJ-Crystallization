import WindowAudit.Basic
import Mathlib.Tactic.LinearCombination

/-! Two triangular patches with the correct row spacing. -/
noncomputable section
open Finset
namespace WindowAudit

def b : ℝ := Real.sqrt 3 / 2
theorem bpos : 0 < b := by unfold b; positivity
theorem bsq : b^2 = 3 / 4 := by
  unfold b
  rw [div_pow,Real.sq_sqrt (by norm_num)]
  norm_num
theorem ble : b ≤ 1 := by nlinarith [bsq]

def axis (m : ℕ) := Finset.Ico (0 : ℤ) (m : ℤ)
def block (m : ℕ) : Finset Z := axis m ×ˢ axis m
@[simp] theorem card_axis (m : ℕ) : (axis m).card = m := by simp [axis,Int.card_Ico]
@[simp] theorem card_block (m : ℕ) : (block m).card = m^2 := by simp [block,sq]
theorem bounds {m : ℕ} {k : ℤ} (hk : k ∈ axis m) : 0 ≤ (k : ℝ) ∧ (k : ℝ) < m := by
  simp only [axis,mem_Ico] at hk
  exact_mod_cast hk

def Q (u : Z) : ℝ := (u.1 : ℝ)^2 + (u.1 : ℝ)*u.2 + (u.2 : ℝ)^2
@[simp] theorem Q_zero : Q 0 = 0 := by simp [Q]
theorem Q_control (u : Z) : (u.1 : ℝ)^2 + (u.2 : ℝ)^2 ≤ 2 * Q u := by
  unfold Q
  nlinarith [sq_nonneg ((u.1:ℝ) + u.2)]
theorem Q_nonneg (u : Z) : 0 ≤ Q u := by
  nlinarith [Q_control u,sq_nonneg (u.1:ℝ),sq_nonneg (u.2:ℝ)]
theorem Q_min (u : Z) (hne : u ≠ 0) : 1 ≤ Q u := by
  have hh : (0:ℤ) < u.1^2 + u.1*u.2 + u.2^2 := by
    by_contra! h
    have h0 : u.1^2 + u.2^2 ≤ 0 := by nlinarith [sq_nonneg (u.1+u.2)]
    apply hne
    exact Prod.ext (by change u.1 = 0; nlinarith [sq_nonneg u.2])
      (by change u.2 = 0; nlinarith [sq_nonneg u.1])
  unfold Q
  exact_mod_cast (show (1:ℤ) ≤ u.1^2 + u.1*u.2 + u.2^2 by omega)

def lo (u : Z) : P := ((u.1 : ℝ) + u.2 / 2, -b * u.2)
def hi (m : ℕ) (u : Z) : P := ((u.1 : ℝ) + u.2 / 2, b * (2*m + u.2))
def X (m : ℕ) : Finset P := ((block m).image lo) ∪ ((block m).image (hi m))

theorem lo_d2 (u v : Z) : d2 (lo u) (lo v) = Q (v-u) := by
  simp only [lo,d2,Q,Prod.fst_sub,Prod.snd_sub,Int.cast_sub]
  linear_combination ((u.2:ℝ) - v.2)^2 * bsq

theorem hi_d2 (m : ℕ) (u v : Z) : d2 (hi m u) (hi m v) = Q (v-u) := by
  simp only [hi,d2,Q,Prod.fst_sub,Prod.snd_sub,Int.cast_sub]
  linear_combination ((u.2:ℝ) - v.2)^2 * bsq

theorem cross_d2 {m : ℕ} {u v : Z} (hu : u ∈ block m) (hv : v ∈ block m) :
    3 * (m:ℝ)^2 ≤ d2 (lo u) (hi m v) := by
  have huy := (bounds (mem_product.mp hu).2).1
  have hvy := (bounds (mem_product.mp hv).2).1
  have hle : 2*b*m ≤ (hi m v).2 - (lo u).2 := by
    simp only [hi,lo]
    nlinarith [mul_nonneg bpos.le huy,mul_nonneg bpos.le hvy]
  have hsq := pow_le_pow_left₀ (by have := bpos; positivity) hle 2
  have eq : (2*b*m)^2 = 3 * (m:ℝ)^2 := by rw [mul_pow, mul_pow, bsq];ring
  rw [eq] at hsq
  unfold d2
  nlinarith [sq_nonneg ((lo u).1 - (hi m v).1)]

theorem same_sep {f : Z → P} (hf : ∀ u v, d2 (f u) (f v) = Q (v-u))
    {u v : Z} (hne : u ≠ v) : 1 ≤ d2 (f u) (f v) := by
  rw [hf]
  exact Q_min _ (sub_ne_zero.mpr hne.symm)

theorem inj_from_Q {f : Z → P} (hf : ∀ u v, d2 (f u) (f v) = Q (v-u)) :
    Function.Injective f := by
  intro u v h
  by_contra hne
  have hs := same_sep hf hne
  norm_num [h] at hs

theorem cross_sep {m : ℕ} (hm : 1 ≤ m) {u v : Z} (hu : u ∈ block m) (hv : v ∈ block m) :
    1 ≤ d2 (lo u) (hi m v) := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  nlinarith [cross_d2 hu hv]

theorem disjoint_images {m : ℕ} (hm : 1 ≤ m) :
    Disjoint ((block m).image lo) ((block m).image (hi m)) := by
  refine disjoint_left.mpr ?_
  intro p hp hq
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hp
  obtain ⟨v,hv,he⟩ := mem_image.mp hq
  have hs := cross_sep hm hu hv
  norm_num [he] at hs

theorem X_card {m : ℕ} (hm : 1 ≤ m) : (X m).card = 2*m^2 := by
  rw [X,card_union_of_disjoint (disjoint_images hm),card_image_of_injective _ (inj_from_Q lo_d2),
    card_image_of_injective _ (inj_from_Q (hi_d2 m)),card_block,two_mul]

theorem X_separated {m : ℕ} (hm : 1 ≤ m) (a : P) (ha : a ∈ X m) (c : P) (hc : c ∈ X m)
    (hne : a ≠ c) : 1 ≤ d2 a c := by
  simp only [X,mem_union,mem_image] at ha hc
  rcases ha with ⟨u,hu,rfl⟩ | ⟨u,hu,rfl⟩ <;> rcases hc with ⟨v,hv,rfl⟩ | ⟨v,hv,rfl⟩
  · exact same_sep lo_d2 (fun h => hne (congrArg _ h))
  · exact cross_sep hm hu hv
  · rw [d2_symm]; exact cross_sep hm hv hu
  · exact same_sep (hi_d2 m) (fun h => hne (congrArg _ h))

theorem X_box {m : ℕ} (p : P) (hp : p ∈ X m) :
    |p.1| ≤ 3*(m:ℝ) ∧ |p.2| ≤ 3*(m:ℝ) := by
  simp only [X,mem_union,mem_image] at hp
  rcases hp with ⟨u,hu,rfl⟩ | ⟨u,hu,rfl⟩ <;>
    obtain ⟨hx,hy⟩ := mem_product.mp hu <;>
    obtain ⟨hx0,hxm⟩ := bounds hx <;> obtain ⟨hy0,hym⟩ := bounds hy <;>
    simp only [lo,hi,abs_le] <;> have := bpos <;> have hb := ble <;>
    constructor <;> constructor <;> nlinarith

end WindowAudit
