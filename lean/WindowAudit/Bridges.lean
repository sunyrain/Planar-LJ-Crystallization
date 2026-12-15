import WindowAudit.Grid

/-! The old all-segment neighbourhood statement fails even for strict empty circles. -/
noncomputable section
open Finset MeasureTheory Filter Topology
open scoped ENNReal
namespace WindowAudit

def strictEdge (S : Finset P) (e : Edge) : Prop :=
  e.1 ∈ S ∧ e.2 ∈ S ∧ e.1 ≠ e.2 ∧
    ∃ c : P, d2 c e.1 = d2 c e.2 ∧
      ∀ p ∈ S, p ≠ e.1 → p ≠ e.2 → d2 c e.1 < d2 c p

def bridge (m : ℕ) (i : ℤ) : Edge := (lo (i,0), hi m (i,0))
def bridges (m : ℕ) : Finset Edge := (axis m).image (bridge m)
def center (m : ℕ) (i : ℤ) : P := (i,b*m)

theorem bridges_card (m : ℕ) : (bridges m).card = m := by
  rw [bridges,card_image_of_injective,card_axis]
  intro i j h
  have := inj_from_Q lo_d2 (congrArg Prod.fst h)
  exact congrArg Prod.fst this

theorem bridge_d2 (m : ℕ) (i : ℤ) :
    d2 (bridge m i).1 (bridge m i).2 = 3 * (m:ℝ)^2 := by
  simp [bridge,d2,lo,hi]
  linear_combination 4 * (m:ℝ)^2 * bsq

theorem bridge_long {m : ℕ} (hm : 1 ≤ m) (i : ℤ) : 102/100 < lengthE (bridge m i) := by
  have hl : lengthE (bridge m i)^2 = 3 * (m:ℝ)^2 :=
    (lengthE_sq _ _).trans (bridge_d2 m i)
  have hn : 0 ≤ lengthE (bridge m i) := Real.sqrt_nonneg _
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  nlinarith

private theorem gap (m : ℕ) (i : ℤ) (u : Z) (hy : 0 ≤ (u.2 : ℝ)) (hne : u ≠ (i,0)) :
    (b*m)^2 < ((i:ℝ) - ((u.1:ℝ) + u.2/2))^2 + (b*m + b*u.2)^2 := by
  have bm : 0 ≤ b*m := mul_nonneg bpos.le (by positivity)
  by_cases hz : u.2 = 0
  · have hx : (i:ℝ) ≠ u.1 := by
      exact_mod_cast (show i ≠ u.1 from fun h => hne (Prod.ext h.symm hz))
    simpa [hz] using (lt_add_of_pos_left ((b*m)^2) (sq_pos_of_ne_zero (sub_ne_zero.mpr hx)))
  · have ypos : 0 < (u.2:ℝ) := lt_of_le_of_ne hy (by exact_mod_cast Ne.symm hz)
    have hg := mul_pos bpos ypos
    nlinarith [sq_nonneg ((i:ℝ) - ((u.1:ℝ) + u.2/2))]

theorem bridge_strict {m : ℕ} (hm : 1 ≤ m) {i : ℤ} (hi' : i ∈ axis m) :
    strictEdge (X m) (bridge m i) := by
  have hz : (0:ℤ) ∈ axis m := by simp [axis]; omega
  have hv : (i, (0:ℤ)) ∈ block m := mem_product.mpr ⟨hi',hz⟩
  refine ⟨mem_union_left _ (mem_image_of_mem lo hv),
    mem_union_right _ (mem_image_of_mem (hi m) hv), ?_, center m i, ?_, ?_⟩
  · intro h
    have hs := cross_sep hm hv hv
    change lo (i,0) = hi m (i,0) at h
    norm_num [h] at hs
  · simp [center,bridge,d2,hi,lo];ring
  · intro p hp h1 h2
    have ht : d2 (center m i) (bridge m i).1 = (b*m)^2 := by simp [bridge,lo,d2,center]
    rw [ht]
    simp only [X,mem_union,mem_image] at hp
    rcases hp with ⟨u,hu,rfl⟩ | ⟨u,hu,rfl⟩
    · have h := gap m i u (bounds (mem_product.mp hu).2).1 (fun h => h1 (congrArg lo h))
      simp only [d2,center,lo]
      convert h using 1
      ring
    · have h := gap m i u (bounds (mem_product.mp hu).2).1 (fun h => h2 (congrArg (hi m) h))
      simp only [d2,center,hi]
      convert h using 1
      ring

def along (e : Edge) (t : ℝ) : P :=
  ((1-t)*e.1.1+t*e.2.1, (1-t)*e.1.2+t*e.2.2)

def edgeTubes (S : Finset P) (δ H : ℝ) : Set P :=
  {p | ∃ e, strictEdge S e ∧ strained δ e ∧
    ∃ t ∈ Set.Icc (0:ℝ) 1, d2 p (along e t) < H^2}

def rect (m : ℕ) : Set P :=
  Set.Ico (0:ℝ) (m:ℝ) ×ˢ Set.Ico (0:ℝ) (2*b*m)

theorem covered {m : ℕ} (hm : 1 ≤ m) {δ H : ℝ} (hδ : δ ≤ 2/100) (hH : 1 ≤ H) :
    rect m ⊆ edgeTubes (X m) δ H := by
  rintro ⟨x,y⟩ ⟨⟨hx,hxm⟩,⟨hy,hym⟩⟩
  change 0 ≤ x at hx
  change x < (m:ℝ) at hxm
  change 0 ≤ y at hy
  change y < 2*b*m at hym
  let i := ⌊x⌋
  have hl : (i:ℝ) ≤ x := Int.floor_le x
  have hr : x < (i:ℝ)+1 := Int.lt_floor_add_one x
  have hi' : i ∈ axis m :=
    mem_Ico.mpr ⟨Int.floor_nonneg.mpr hx, by exact_mod_cast hl.trans_lt hxm⟩
  have hv : 0 < 2*b*m := hy.trans_lt hym
  refine ⟨bridge m i, bridge_strict hm hi', ?_, y/(2*b*m),
    ⟨div_nonneg hy hv.le, (div_le_one hv).mpr hym.le⟩, ?_⟩
  · unfold strained
    apply lt_of_lt_of_le _ (le_abs_self _)
    linarith [bridge_long hm i]
  · have hseg : along (bridge m i) (y/(2*b*m)) = ((i:ℝ),y) := by
      ext <;> simp [along,bridge,lo,hi]
      · ring
      · rw [show b*(2*(m:ℝ)) = 2*b*m by ring, div_mul_cancel₀ _ hv.ne']
    rw [hseg]
    simp only [d2,sub_self,zero_pow (by decide : 2 ≠ 0),add_zero]
    nlinarith

theorem rect_volume (m : ℕ) :
    volume (rect m) = ENNReal.ofReal (2 * (m:ℝ)^2 * b) := by
  rw [rect, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Ico,
    sub_zero,sub_zero,← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

theorem macroscopic_lower {m : ℕ} (hm : 1 ≤ m) {δ H : ℝ} (hδ : δ ≤ 2/100) (hH : 1 ≤ H) :
    ENNReal.ofReal b ≤ volume (edgeTubes (X m) δ H) / (X m).card := by
  have hpos : 0 < (X m).card := by rw [X_card hm]; positivity
  apply (ENNReal.le_div_iff_mul_le (Or.inl (by exact_mod_cast hpos.ne'))
    (Or.inl (by simp))).mpr
  refine le_trans ?_ (measure_mono (covered hm hδ hH))
  rw [rect_volume,← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul bpos.le,X_card hm]
  push_cast
  exact le_of_eq (congrArg _ (by ring : b * (2*(m:ℝ)^2) = 2*(m:ℝ)^2*b))

theorem old_area_not_vanishing {δ H : ℝ} (hδ : δ ≤ 2/100) (hH : 1 ≤ H) :
    ¬ Tendsto (fun m : ℕ => volume (edgeTubes (X m) δ H) / (X m).card) atTop (𝓝 0) := by
  intro h
  have hb : (0:ℝ≥0∞) < ENNReal.ofReal b := ENNReal.ofReal_pos.mpr bpos
  exact hb.not_ge (le_of_tendsto_of_tendsto tendsto_const_nhds h
    (eventually_atTop.2 ⟨1,fun _ hm => macroscopic_lower hm hδ hH⟩))

end WindowAudit
