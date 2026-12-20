import CapRimPair

noncomputable section
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
namespace PlanarLJ.Cap.Rim

section
variable {B : Bulk ℝ} {ν x y v : Pt} {C : Cell B ν} {m : ℕ}

theorem nearby_index (hm : 0 < m) {t : ℝ} (hl : -3/2 < t) (hr : t < 3/2) :
    ∃ s ∈ axis m, -1 ≤ s ∧ s ≤ 1 ∧ (t-s)^2 ≤ 1/4 := by
  obtain ⟨j,hj,hj'⟩ := near_integer t
  have hl' : (-2:ℤ) < j := by exact_mod_cast (show (-2:ℝ) < j by linarith)
  have hr' : j < 2 := by exact_mod_cast (show (j:ℝ) < 2 by linarith)
  have hh : (t-(j:ℝ))^2 ≤ 1/4 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hj) (sub_nonneg.mpr hj')]
  refine ⟨(j:ℝ),axisMono (show 1 ≤ m from hm) ?_,?_,?_,hh⟩
  · have h : j = -1 ∨ j = 0 ∨ j = 1 := by omega
    rcases h with rfl|rfl|rfl <;> simp [axis,natR_real]
  · exact_mod_cast (by omega : (-1:ℤ) ≤ j)
  · exact_mod_cast (by omega : j ≤ 1)

/-- The first lattice box covers the unit disk with squared radius 7/16.
Rounding the second coordinate before the first avoids a larger radius. -/
theorem nearby_box (hb : B.correct) (hm : 0 < m) {b : Pt} (h : norm2 b < 1) :
    ∃ a ∈ latticeBox B.b m, d2 b a ≤ 7/16 := by
  unfold norm2 dot at h
  have h₁ : -1 < b.1 ∧ b.1 < 1 := by
    apply abs_lt.mp
    simpa using (sq_lt_sq.mp (show b.1^2 < 1^2 by nlinarith [sq_nonneg b.2]))
  have h₂ : -1 < b.2 ∧ b.2 < 1 := by
    apply abs_lt.mp
    simpa using (sq_lt_sq.mp (show b.2^2 < 1^2 by nlinarith [sq_nonneg b.1]))
  have hB : 2/3 < B.b := by nlinarith [hb.1,hb.2.1]
  obtain ⟨j,hj,hjl,hjr,hje⟩ := nearby_index hm (t:=b.2/B.b)
    ((lt_div_iff₀ hb.1).mpr (by linarith [h₂.1])) ((div_lt_iff₀ hb.1).mpr (by linarith [h₂.2]))
  obtain ⟨i,hi,_,_,hie⟩ := nearby_index hm (t:=b.1-j/2)
    (by linarith [h₁.1]) (by linarith [h₁.2])
  have hj' := mul_le_mul_of_nonneg_left hje (sq_nonneg B.b)
  rw [← mul_pow,mul_sub,mul_div_cancel₀ _ hb.1.ne'] at hj'
  refine ⟨latticePoint B.b i j,(enumerateBox B.b m).mem_iff.mp
    (List.mem_flatMap.mpr ⟨i,hi,List.mem_map.mpr ⟨j,hj,rfl⟩⟩),?_⟩
  simp only [d2,norm2,dot,csub,latticePoint]
  linarith only [hie,hj',hb.2.1]

theorem triangle_weighted (x y z : Pt) :
    2*d2 x y ≤ 3*d2 x z + 6*d2 y z := by
  simp only [d2,norm2,dot,csub]
  linarith only [sq_nonneg (x.1+2*y.1-3*z.1),sq_nonneg (x.2+2*y.2-3*z.2)]

/-- A one-sided list of supplied neighbours. Both injectivity and the
absence of any additional repulsive interaction follow from geometry. -/
def Stencil (C : Cell B ν) (x : Pt) (m : ℕ) (γ : Pt → ℝ) (v : Pt) :=
  ∀ a ∈ latticeBox B.b m, ∃ y, C.member y ∧ CloseBond x y a v (γ a) (tol m)

theorem local_error (hb : B.correct) {a : Pt} (ha : a ∈ latticeBox B.b m)
    {γ : ℝ} (h : CloseBond x y a v γ (tol m)) :
    d2 (csub y x) a ≤ 1/144 := by
  have hp := boxRadius hb.2.1 ha
  rw [natR_real] at hp
  apply h.1.trans
  apply (mul_le_mul_of_nonneg_left hp (sq_nonneg _)).trans
  unfold tol
  field_simp
  linarith only [Nat.cast_nonneg (α:=ℝ) m]

theorem stencil_rows (hb : B.correct) (hm : 0 < m) {γ : Pt → ℝ}
    (h : Stencil C x m γ v) :
    ∃ F : Pt → Pt, (∀ a ∈ latticeBox B.b m,
      CloseBond x (F a) a v (γ a) (tol m)) ∧
      ∀ᶠ k in atTop, cellRow B ν C.l C.X k x ≤
        rowDelta B ((latticeBox B.b m).map F) x := by
  unfold Stencil at h
  choose! F hF using h
  refine ⟨F,fun a ha => (hF a ha).2,C.trim hb ?_ ?_ ?_⟩
  · apply List.Nodup.map_on _ (latticeNodup hb.1 m)
    intro a ha b hb' he
    by_contra hn
    have h₁ := local_error hb ha (hF a ha).2
    have h₂ := local_error hb hb' (hF b hb').2
    rw [he] at h₁
    linarith only [h₁,h₂,triangle_weighted a b (csub (F b) x),
      distSymm a (csub (F b) x),distSymm b (csub (F b) x),
      latticeSep hb.2.1 (boxLattice _ _ _ ha) (boxLattice _ _ _ hb') hn]
  · intro y hy
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hy
    exact (hF a ha).1
  intro y hy hd
  rw [distSymm] at hd
  obtain ⟨a,ha,h₁⟩ := nearby_box hb hm (b:=csub y x) hd
  refine List.mem_map.mpr ⟨a,ha,?_⟩
  by_contra hn
  have h₂ := local_error hb ha (hF a ha).2
  have he : d2 (csub y x) (csub (F a) x) = d2 (F a) y := by
    simp only [d2,norm2,dot,csub]
    ring
  linarith only [h₁,h₂,he,triangle_weighted (csub y x) (csub (F a) x) a,
    C.ok.2.2.2 (F a) y (hF a ha).1 hy hn]

end

section
variable {B : Bulk ℝ} {ν x y v : Pt} {C : Cell B ν} {m : ℕ} {γ : Pt → ℝ}

/-- Only the finite box used to test a site enters its linear term. -/
def inclination (B : Bulk ℝ) (m : ℕ) (γ : Pt → ℝ) : Pt :=
  let force := fun a => coefficient B a (γ a)
  let X := latticeBox B.b m
  scale (1/2) (vsum X (fun a => (force a).1),vsum X (fun a => (force a).2))

theorem inclination_apply (B : Bulk ℝ) (m : ℕ) (γ : Pt → ℝ) (v : Pt) :
    vsum (latticeBox B.b m) (fun a => dot (coefficient B a (γ a)) v) =
      2*dot (inclination B m γ) v := by
  simp only [inclination,scale,dot,mul_comm _ v.1,mul_comm _ v.2,sum_add,sum_mul]
  ring

theorem lattice_price (hb : B.correct) (m : ℕ) :
    rowDelta B (latticeBox B.b m) origin ≤ 3072*unitCost m ∧
    vsum (latticeBox B.b m) (coeff B origin) ≤ 77 := by
  have h₁ := rowError hb m
  have he : (plusP origin : Pt → Pt) = id := by
    funext z
    ext <;> simp [plusP,origin]
  rw [← translatedRow B origin,he,List.map_id,err,natR_real,natR_real] at h₁
  push_cast at h₁
  have h₀ : origin ∈ latticeBox B.b m := by
    clear h₁
    induction m with
    | zero => exact List.mem_cons_self
    | succ m ih => exact List.mem_append.mpr (Or.inr ih)
  have h₂ := coeff_total hb (by norm_num : (0:ℝ) < 1) (latticeSepBox hb.1 hb.2.1 m) h₀
  unfold rowDelta unitCost
  constructor
  · simp only [div_eq_mul_inv] at h₁ ⊢
    linarith only [h₁]
  · linarith only [h₂,alphaTwo hb]

theorem lattice_bond (hb : B.correct) {a : Pt} (ha : a ∈ latticeBox B.b m)
    (h : CloseBond x y a v (γ a) (tol m)) :
    pair B x y ≤ pair B origin a + dot (coefficient B a (γ a)) v +
      1200018*(tol m)^2*coeff B origin a := by
  by_cases he : a = origin
  · subst a
    have hh := h.1
    rw [distZero,normOrigin,mul_zero] at hh
    have hy : y = x := by
      by_contra hn
      exact (not_le.mpr (squarePos y x hn)) hh
    simp [hy,pair,coefficient,coeff,scale,dot]
  apply bond_price hb (tol_pos _) (tol_small _) _ h
  rw [← distZero]
  exact latticeSep hb.2.1 (boxLattice _ _ _ ha) (latticeOrigin _) he

theorem price_bound (m : ℕ) :
    3072*unitCost m + 1200018*(tol m)^2*77/2 ≤ cost m := by
  unfold cost unitCost tol
  field_simp
  linarith only [Nat.cast_nonneg (α:=ℝ) m]

theorem stencil_row (hb : B.correct) (hm : 0 < m) (h : Stencil C x m γ v) :
    ∀ᶠ k in atTop, cellRow B ν C.l C.X k x ≤ dot (inclination B m γ) v + cost m := by
  obtain ⟨F,hF,he⟩ := stencil_rows hb hm h
  let X := latticeBox B.b m
  have hs := sumCompare X (fun a => pair B x (F a))
    (fun a => pair B origin a + dot (coefficient B a (γ a)) v +
      1200018*(tol m)^2*coeff B origin a)
    (fun a ha => lattice_bond hb ha (hF a ha))
  unfold X at hs
  rw [sum_add,sum_add,sum_mul,inclination_apply] at hs
  obtain ⟨ht,hc⟩ := lattice_price hb m
  have hh := mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 1200018*(tol m)^2)
  filter_upwards [he] with k hk
  rw [rowDelta,sumMap] at hk
  rw [rowDelta] at ht
  linarith only [hk,hs,ht,hh,price_bound m]

/-- Constant translations, exact lattice plateaus and deep rows share
the same test. Depth zero pays the crude bound and requires no neighbours. -/
def Regular (C : Cell B ν) (x : Pt) (m : ℕ) :=
  0 < m → Stencil C x m (fun _ => 0) origin

theorem regular_row (hb : B.correct) (hx : x ∈ C.X) (h : Regular C x m) :
    ∀ᶠ k in atTop, cellRow B ν C.l C.X k x ≤ cost m := by
  rcases Nat.eq_zero_or_pos m with rfl|hm
  · filter_upwards [C.crude_row hb hx] with k hk
    exact hk.trans (by norm_num [cost,unitCost])
  simpa only [dot,origin,mul_zero,zero_add] using stencil_row hb hm (h hm)

end

section
variable {B : Bulk ℝ} {ν v : Pt} {C : Cell B ν}

theorem directed_round (t c : ℝ) : ∃ j : ℤ, |t-j| ≤ 1 ∧ c*(t-j) ≤ 0 := by
  rcases le_total c 0 with h|h
  · refine ⟨⌊t⌋,abs_le.mpr ?_,mul_nonpos_of_nonpos_of_nonneg h (sub_nonneg.mpr (Int.floor_le _))⟩
    constructor <;> linarith [Int.floor_le t,Int.lt_floor_add_one t]
  · refine ⟨⌈t⌉,abs_le.mpr ?_,mul_nonpos_of_nonneg_of_nonpos h (sub_nonpos.mpr (Int.le_ceil _))⟩
    constructor <;> linarith [Int.le_ceil t,Int.ceil_lt_add_one t]

/-- The representative may be chosen before taking a limit and before
any perturbed site is clipped against the sides of the box. -/
def Represents (b : ℝ) (τ v : Pt) := Lattice b (csub τ v) ∧ norm2 v ≤ 4

theorem representative (hb : B.correct) (τ f : Pt) :
    ∃ v, Represents B.b τ v ∧ dot f v ≤ 0 := by
  let y := τ.2/B.b
  let x := τ.1-y/2
  obtain ⟨i,hi,hx⟩ := directed_round x f.1
  obtain ⟨j,hj,hy⟩ := directed_round y (f.1/2+f.2*B.b)
  refine ⟨latticePoint B.b (x-i) (y-j),⟨⟨i,j,?_⟩,?_⟩,?_⟩
  · ext
    · simp only [latticePoint,csub,intR_real,x]
      ring
    · simp only [latticePoint,csub,intR_real,mul_sub,y,mul_div_cancel₀ _ hb.1.ne']
      ring
  · rw [triMetric hb.2.1]
    have hi' := pow_le_pow_left₀ (abs_nonneg _) hi 2
    have hj' := pow_le_pow_left₀ (abs_nonneg _) hj 2
    rw [sq_abs] at hi' hj'
    nlinarith only [hi',hj',sq_nonneg (x-i-(y-j))]
  · simp only [dot,latticePoint]
    linarith only [hx,hy]

/-- The central indices, ramp function and matching depth are fixed
independently of the representative chosen for the piece. -/
structure Panel where
  core : Finset Pt
  shift : Pt
  ramp : Pt → ℝ
  m : ℕ
  pos : 0 < m

namespace Panel

def step (P : Panel) (p a : Pt) := P.ramp (plusP p a) - P.ramp p

def force (P : Panel) (B : Bulk ℝ) := ∑ p ∈ P.core, inclination B P.m (P.step p)

def placed (P : Panel) (q : Pt → Pt) := P.core.image q

variable {P : Panel} {q : Pt → Pt} {depth : Pt → ℕ}

structure Match (P : Panel) (C : Cell B ν) (v : Pt) (q : Pt → Pt) (depth : Pt → ℕ) : Prop where
  inj : Set.InjOn q ↑P.core
  inside : ∀ p ∈ P.core, q p ∈ C.X
  size : ∀ p ∈ P.core, depth (q p) = P.m
  cover : ∀ p ∈ P.core, Stencil C (q p) P.m (P.step p) v

theorem panel_bound (hb : B.correct) (h : P.Match C v q depth)
    (hv : dot (P.force B) v ≤ 0) :
    ∀ᶠ k in atTop, ∑ x ∈ P.placed q,
      (cellRow B ν C.l C.X k x - cost (depth x)) ≤ 0 := by
  have he : ∀ᶠ k in atTop, ∀ p ∈ P.core,
      cellRow B ν C.l C.X k (q p) - cost (depth (q p)) ≤
        dot (inclination B P.m (P.step p)) v := by
    apply (Finset.eventually_all _).mpr
    intro p hp
    filter_upwards [stencil_row hb P.pos (h.cover p hp)] with k hk
    rw [h.size p hp,sub_le_iff_le_add]
    exact hk
  filter_upwards [he] with k hk
  rw [placed,Finset.sum_image h.inj]
  apply (Finset.sum_le_sum hk).trans
  simpa only [force,dot,Prod.fst_sum,Prod.snd_sum,Finset.sum_mul,Finset.sum_add_distrib] using hv

end Panel

end

end PlanarLJ.Cap.Rim
