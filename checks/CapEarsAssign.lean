import CapEarsCircle

noncomputable section
open PlanarLJ.Analysis
namespace PlanarLJ.Cap.Flux
open scoped Classical

variable {X : Set ℂ} {a b c : ℂ}

/-- Correct only the part of v outside the closed disc of radius h. -/
private def trim (v : ℂ) (h : ℝ) : ℂ :=
  if ‖v‖ ≤ h then 0 else ((h/‖v‖ : ℝ) : ℂ) * v - v

private theorem trim_ok (v : ℂ) {h : ℝ} (hh : 0 ≤ h) :
    ‖v + trim v h‖ ≤ h ∧ ‖trim v h‖ = max 0 (‖v‖ - h) := by
  unfold trim
  by_cases he : ‖v‖ ≤ h
  · simp only [if_pos he,add_zero,norm_zero,max_eq_left (sub_nonpos.mpr he),and_true]
    exact he
  have hp := lt_of_not_ge he
  have hv := hh.trans_lt hp
  have hu : h/‖v‖ ≤ 1 := (div_le_one hv).mpr hp.le
  rw [if_neg he,max_eq_right (sub_nonneg.mpr hp.le)]
  constructor
  · rw [add_sub_cancel,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),
      div_mul_cancel₀ _ hv.ne']
  have hl : ((h/‖v‖ : ℝ) : ℂ)*v-v = ((h/‖v‖-1:ℝ):ℂ)*v := by
    rw [Complex.ofReal_sub,Complex.ofReal_one,sub_mul,one_mul]
  rw [hl,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr hu),
    neg_mul,sub_mul,div_mul_cancel₀ _ hv.ne',one_mul,neg_sub]

def earFix (x y : ℂ) : ℂ :=
  trim (shortFlux x + shortFlux y) (26/9*(score ‖x‖ + score ‖y‖ + Dcost))

theorem earFix_ok (x y : ℂ) :
    ‖shortFlux x + shortFlux y + earFix x y‖ ≤ 26/9*(score ‖x‖ + score ‖y‖ + Dcost) ∧
    ‖earFix x y‖ = max 0 (‖shortFlux x + shortFlux y‖ - 26/9*(score ‖x‖ + score ‖y‖ + Dcost)) :=
  trim_ok _ (by have := score_nonneg ‖x‖; have := score_nonneg ‖y‖; unfold Dcost; positivity)

private theorem fix_cap {x y : ℂ} (hx : Short x) (hy : Short y) :
    ‖earFix x y‖ ≤ 7713/10000 := by
  rw [(earFix_ok x y).2,Dcost]
  refine max_le (by norm_num) ?_
  linarith only [norm_add_le (shortFlux x) (shortFlux y),
    (scalar_short hx).trans (min_le_left _ _),(scalar_short hy).trans (min_le_left _ _)]

private theorem fix_cutoff {x y : ℂ} (hx : Short x) (hy : Short y)
    (hl : 210/100 ≤ ‖x+y‖) : earFix x y = 0 := by
  rw [← norm_eq_zero,(earFix_ok x y).2,Dcost]
  apply max_eq_left
  linarith only [hl,norm_add_le x y,norm_add_le (shortFlux x) (shortFlux y),
    (scalar_short hx).trans (min_le_right _ _),(scalar_short hy).trans (min_le_right _ _)]

def hasEar (X : Set ℂ) (a b : ℂ) : Prop := ∃ c, Ear X a b c

def both (X : Set ℂ) (a b : ℂ) : Prop := hasEar X a b ∧ hasEar X b a

private def side (X : Set ℂ) (a b : ℂ) : ℂ :=
  if h : hasEar X a b then earFix (h.choose-b) (a-h.choose) else 0

theorem both_length (h : both X a b) : ‖b-a‖ ≤ 1584/1000 :=
  double_length h.1.choose_spec h.2.choose_spec

private theorem side_cap (hs : Spaced X) (a b : ℂ) : ‖side X a b‖ ≤ 7713/10000 := by
  unfold side
  split
  · next h =>
      obtain ⟨hx,hy⟩ := h.choose_spec.shorts hs
      exact fix_cap hx hy
  norm_num

private theorem side_cutoff (hs : Spaced X) (hl : 210/100 ≤ ‖b-a‖) : side X a b = 0 := by
  unfold side
  split
  · next h =>
      obtain ⟨hx,hy⟩ := h.choose_spec.shorts hs
      apply fix_cutoff hx hy
      rwa [show h.choose-b+(a-h.choose) = a-b by ring,norm_sub_rev]
  rfl

/-- The two-ear value is fixed by the directed edge. In all other
cases at most one side supplies a nonzero correction. -/
def longFlux (X : Set ℂ) (a b : ℂ) : ℂ :=
  if both X a b then -((b-a)/(‖b-a‖:ℂ))^5 else side X a b - side X b a

theorem longFlux_neg (X : Set ℂ) (a b : ℂ) : longFlux X b a = -longFlux X a b := by
  have he : both X b a ↔ both X a b := and_comm
  rw [longFlux,longFlux,if_congr he rfl rfl,norm_sub_rev a b]
  split
  · rw [show a-b = -(b-a) by ring,neg_div]
    ring
  rw [neg_sub]

theorem longFlux_one (hs : Spaced X) (h : Ear X a b c) (hn : ¬both X a b) :
    longFlux X a b = earFix (c-b) (a-c) := by
  have hl : hasEar X a b := ⟨c,h⟩
  have hr : ¬hasEar X b a := fun hr => hn ⟨hl,hr⟩
  rw [longFlux,if_neg hn,side,side,dif_pos hl,dif_neg hr,sub_zero,h.unique hs hl.choose_spec.toFace]

theorem longFlux_cap (hs : Spaced X) (hn : ¬both X a b) :
    ‖longFlux X a b‖ ≤ 7713/10000 := by
  rw [longFlux,if_neg hn]
  by_cases h : hasEar X a b
  · have hr : ¬hasEar X b a := fun hr => hn ⟨h,hr⟩
    rw [show side X b a = 0 from dif_neg hr,sub_zero]
    exact side_cap hs a b
  rw [show side X a b = 0 from dif_neg h,zero_sub,norm_neg]
  exact side_cap hs b a

theorem longFlux_cutoff (hs : Spaced X) (hl : 210/100 ≤ ‖b-a‖) : longFlux X a b = 0 := by
  have hn : ¬both X a b := fun h => by linarith only [hl,both_length h]
  rw [longFlux,if_neg hn,side_cutoff hs hl,side_cutoff hs (by rwa [norm_sub_rev]),sub_zero]

/-- A single assignment on ordered pairs, independent of the test
function and of any choice of Delaunay diagonals. -/
def assign (X : Set ℂ) (a b : ℂ) : ℂ :=
  if ‖b-a‖ < 112/100 then shortFlux (b-a)
  else if ‖b-a‖ < 131/100 then 0 else longFlux X a b

theorem assign_neg (X : Set ℂ) (a b : ℂ) : assign X b a = -assign X a b := by
  rw [assign,assign,norm_sub_rev a b]
  split
  · rw [show a-b = -(b-a) by ring,shortFlux_neg]
  split
  · rw [neg_zero]
  exact longFlux_neg X a b

theorem assign_short (X : Set ℂ) (hs : ‖b-a‖ < 112/100) : assign X a b = shortFlux (b-a) :=
  if_pos hs

theorem assign_middle (X : Set ℂ) (hl : 112/100 ≤ ‖b-a‖) (hu : ‖b-a‖ < 131/100) :
    assign X a b = 0 := by rw [assign,if_neg hl.not_gt,if_pos hu]

theorem assign_long (X : Set ℂ) (hl : 131/100 ≤ ‖b-a‖) : assign X a b = longFlux X a b := by
  rw [assign,if_neg (show ¬ ‖b-a‖ < 112/100 by linarith),if_neg hl.not_gt]

theorem assign_cutoff (hs : Spaced X) (hl : 210/100 ≤ ‖b-a‖) : assign X a b = 0 := by
  rw [assign_long X (by linarith),longFlux_cutoff hs hl]

end PlanarLJ.Cap.Flux
