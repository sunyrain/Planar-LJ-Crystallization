import CapEarsAssign

noncomputable section
open PlanarLJ.Analysis
namespace PlanarLJ.Cap.Flux

variable {X : Set ℂ} {a b c : ℂ}

private theorem long_bound (hs : Spaced X) (hl : 131/100 ≤ ‖b-a‖) :
    ‖longFlux X a b‖ ≤ 1 := by
  by_cases h : both X a b
  · have hp : 0 < ‖b-a‖ := by linarith
    rw [longFlux,if_pos h,norm_neg,norm_pow,norm_div,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hp,div_self hp.ne',one_pow]
  linarith only [longFlux_cap hs h]

/-- The pointwise budget also applies to edges on the hull. -/
theorem assign_edge (hs : Spaced X) (h : 855/1000 ≤ ‖b-a‖) :
    ‖assign X a b‖ ≤ 10284/10000 + 26/9*score ‖b-a‖ := by
  rcases lt_or_ge ‖b-a‖ (112/100) with hl|hl
  · rw [assign_short X hl]
    linarith only [(scalar_short (x:=b-a) ⟨h,hl.le⟩).trans (min_le_left _ _)]
  rcases lt_or_ge ‖b-a‖ (131/100) with hu|hu
  · rw [assign_middle X hl hu,norm_zero]
    linarith only [score_nonneg ‖b-a‖]
  rw [assign_long X hu]
  linarith only [long_bound hs hu,score_nonneg ‖b-a‖]

/-- A nonshort side of a triangle with at least two nonshort sides
has no ear on the triangle's own side of its supporting line. -/
private theorem discount (hs : Spaced X) (h : Face X a b c)
    (hl : 112/100 ≤ ‖b-a‖) (ho : 112/100 ≤ ‖c-b‖ ∨ 112/100 ≤ ‖a-c‖) :
    ‖assign X a b‖ - 26/9*score ‖b-a‖ ≤ -(10284/10000)/2 := by
  rcases lt_or_ge ‖b-a‖ (131/100) with hu|hu
  · rw [assign_middle X hl hu,norm_zero]
    obtain ⟨h₁,h₂⟩ := scalar_middle hl hu.le
    linarith only [h₁,h₂]
  have hn : ¬both X a b := by
    rintro ⟨⟨d,hd⟩,_⟩
    obtain rfl := hd.unique hs h
    exact ho.elim hd.left.not_ge hd.right.not_ge
  rw [assign_long X hu,score,if_neg hu.not_gt,Dcost]
  linarith only [longFlux_cap hs hn]

private def Paid (X : Set ℂ) (a b c : ℂ) : Prop :=
  ‖assign X a b + assign X b c + assign X c a‖ ≤
    26/9 * (score ‖b-a‖ + score ‖c-b‖ + score ‖a-c‖)

private theorem Paid.rot (h : Paid X a b c) : Paid X b c a := by
  simpa only [Paid,add_assoc,add_left_comm,add_comm] using h

private theorem two_nonshort (hs : Spaced X) (h : Face X a b c)
    (h₁ : 112/100 ≤ ‖b-a‖) (h₂ : 112/100 ≤ ‖c-b‖) : Paid X a b c := by
  unfold Paid
  linarith only [discount hs h h₁ (.inl h₂),discount hs h.rot h₂ (.inr h₁),
    assign_edge hs (h.rot.rot.lower hs),norm_add_le (assign X a b) (assign X b c),
    norm_add_le (assign X a b + assign X b c) (assign X c a)]

private theorem two_short (hs : Spaced X) (h : Face X a b c)
    (hx : ‖c-b‖ < 112/100) (hy : ‖a-c‖ < 112/100) : Paid X a b c := by
  have he : Ear X a b c := ⟨h,hx,hy⟩
  obtain ⟨sx,sy⟩ := he.shorts hs
  have ht : c-b+(a-c)+(b-a) = 0 := by ring
  suffices Paid X b c a from this.rot.rot
  rw [Paid,assign_short X hx,assign_short X hy]
  rcases lt_or_ge ‖b-a‖ (112/100) with hl|hl
  · rw [assign_short X hl]
    exact three_short ht sx sy ⟨h.lower hs,hl.le⟩
  rcases lt_or_ge ‖b-a‖ (131/100) with hu|hu
  · rw [assign_middle X hl hu,add_zero]
    exact two_middle ht sx sy hl hu.le
  rw [assign_long X hu]
  by_cases hb : both X a b
  · rw [longFlux,if_pos hb,← sub_eq_add_neg]
    exact double_ear ht sx sy hu (both_length hb)
  rw [longFlux_one hs he hb,show score ‖b-a‖ = Dcost from if_neg hu.not_gt]
  exact (earFix_ok _ _).1

/-- The same odd assignment controls all empty-circle faces at once,
including triangles from different resolutions of a cocircular tie. -/
theorem assign_face (hs : Spaced X) (h : Face X a b c) :
    ‖assign X a b + assign X b c + assign X c a‖ ≤
      26/9 * (score ‖b-a‖ + score ‖c-b‖ + score ‖a-c‖) := by
  rcases lt_or_ge ‖b-a‖ (112/100) with ha|ha
  · rcases lt_or_ge ‖c-b‖ (112/100) with hb|hb
    · exact (two_short hs h.rot.rot ha hb).rot
    rcases lt_or_ge ‖a-c‖ (112/100) with hc|hc
    · exact (two_short hs h.rot hc ha).rot.rot
    exact (two_nonshort hs h.rot hb hc).rot.rot
  rcases lt_or_ge ‖c-b‖ (112/100) with hb|hb
  · rcases lt_or_ge ‖a-c‖ (112/100) with hc|hc
    · exact two_short hs h hb hc
    exact (two_nonshort hs h.rot.rot hc ha).rot
  exact two_nonshort hs h ha hb

end PlanarLJ.Cap.Flux
