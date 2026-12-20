import CapTriEdge
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap

namespace Triangulation

open Push Classical
variable {X : Config ℝ} {w : Pt → ℝ} {a b c d : Pt}

structure Facet (X : Config ℝ) (w : Pt → ℝ) (a b c : Pt) : Prop where
  fst : a ∈ X
  snd : b ∈ X
  thd : c ∈ X
  ccw : leftOf a b c
  above : ∀ d ∈ X, d ≠ a → d ≠ b → d ≠ c → 0 < power w a b c d

theorem Facet.rot (h : Facet X w a b c) : Facet X w b c a := by
  refine ⟨h.snd,h.thd,h.fst,leftCyc h.ccw,fun d hd ha hb hc => ?_⟩
  rw [← power_rot w a b c]
  exact h.above d hd hc ha hb

theorem Facet.unique (h : Facet X w a b c) (h' : Facet X w a b d) : c = d := by
  by_contra hn
  have hc := h'.above c h.thd (leftNeq (leftCyc (leftCyc h.ccw)))
    (leftNeq (leftCyc h.ccw)).symm hn
  have hd := h.above d h'.thd (leftNeq (leftCyc (leftCyc h'.ccw)))
    (leftNeq (leftCyc h'.ccw)).symm (Ne.symm hn)
  linarith only [hc,hd,power_rev w a b c d]

theorem Facet.empty (h : Facet X w a b c) (H : Regular X w) : Delaunay X a b c := by
  let r := (d2 a c - projection a b c) / turn a b c
  have ht : 0 < turn a b c := h.ccw
  have hc : d2 a (pole a b r) = d2 c (pole a b r) := by
    apply (sub_eq_zero.mp _).symm
    rw [pole_gap,show r * turn a b c = _ from div_mul_cancel₀ _ ht.ne',sub_self]
  refine ⟨h.fst,h.snd,h.thd,h.ccw,pole a b r,pole_right a b r,hc,fun d hd => ?_⟩
  by_cases ha : d = a
  · exact le_of_eq (by rw [ha])
  by_cases hb : d = b
  · exact le_of_eq (by rw [hb,pole_right a b])
  by_cases h₁ : d = c
  · exact le_of_eq (by rw [h₁,hc])
  have hp := H.circle a h.fst b h.snd c h.thd d hd (h.above d hd ha hb h₁)
  rw [← eq_chord h.ccw d] at hp
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hp ht)

theorem Facet.edge (h : Facet X w a b c) : Edge X w a b := by
  let r := gap w a b c / turn a b c
  have ht : 0 < turn a b c := h.ccw
  have he : ∀ᶠ s in 𝓝[<] r, ∀ d ∈ X, d ≠ a → d ≠ b → s * turn a b d < gap w a b d := by
    apply (eventually_list X).mpr
    intro d hd
    by_cases h₁ : d = a
    · exact Eventually.of_forall fun _ hd' => (hd' h₁).elim
    by_cases h₂ : d = b
    · exact Eventually.of_forall fun _ _ hd' => (hd' h₂).elim
    by_cases h₃ : d = c
    · subst d
      have hh : ∀ᶠ s in 𝓝[<] r, s < r := self_mem_nhdsWithin
      exact hh.mono fun _ hs _ _ => (lt_div_iff₀ ht).mp hs
    have hh : r * turn a b d < gap w a b d := by
      rw [show r = gap w a b c / turn a b c from rfl,div_mul_eq_mul_div,
        div_lt_iff₀ ht]
      linarith only [wedge w a b c d,
        mul_pos (squarePos a b (leftNeq h.ccw)) (h.above d hd h₁ h₂ h₃)]
    have hl : Tendsto (fun s => s * turn a b d) (𝓝[<] r) (𝓝 (r * turn a b d)) :=
      tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.mul continuous_const |>.tendsto r)
    exact (hl.eventually_lt_const hh).mono fun _ hs _ _ => hs
  exact ⟨h.fst,h.snd,leftNeq h.ccw,he.exists⟩

theorem Facet.vacant (h : Facet X w a b c) (hd : Edge X w a d) :
    ¬(leftOf a b d ∧ leftOf a d c) := by
  rintro ⟨h₁,h₂⟩
  have hp := hd.opposite h.thd h.snd h₂ h₁
  have hq := h.above d hd.snd hd.ne.symm (leftNeq (leftCyc h₁)).symm (leftNeq (leftCyc h₂))
  linarith only [hp,hq,power_swap w a b c d]

/-- Slide a strict support towards the left until a third site is met.
The third site is unique, including when an unperturbed circle is tied. -/
theorem Edge.face (h : Edge X w a b) (H : Regular X w) (hl : ∃ c ∈ X, leftOf a b c) :
    ∃ c, Facet X w a b c := by
  let A := X.toFinset.filter (leftOf a b)
  have hA (x) : x ∈ A ↔ x ∈ X ∧ leftOf a b x := by simp [A]
  have ha : A.Nonempty := by
    obtain ⟨c,hc,ht⟩ := hl
    exact ⟨c,(hA c).mpr ⟨hc,ht⟩⟩
  obtain ⟨c,hc,hm⟩ := A.exists_min_image (fun x => gap w a b x / turn a b x) ha
  obtain ⟨hc',ht⟩ := (hA c).mp hc
  have ht' : 0 < turn a b c := ht
  refine ⟨c,h.fst,h.snd,hc',ht,fun d hd h₁ h₂ h₃ => ?_⟩
  rcases lt_trichotomy (turn a b d) 0 with hn|he|hp
  · exact h.opposite hc' hd ht (by change 0 < turn a d b; rw [turn_rev]; exact neg_pos.mpr hn)
  · have hg : 0 < gap w a b d := by
      obtain ⟨r,hr⟩ := h.support
      simpa only [he,mul_zero] using hr d hd h₁ h₂
    apply pos_of_mul_pos_right _ (squarePos _ _ h.ne).le
    rw [← wedge,he,zero_mul,sub_zero]
    exact mul_pos ht' hg
  have hx := (div_le_div_iff₀ ht' hp).mp (hm d ((hA d).mpr ⟨hd,hp⟩))
  have hr := H.separate a h.fst b h.snd c hc' d hd ht h₁ h₂ h₃
  refine lt_of_le_of_ne ?_ hr.symm
  apply nonneg_of_mul_nonneg_right _ (squarePos _ _ h.ne)
  rw [← wedge]
  linarith only [hx]

end Triangulation

end PlanarLJ.Cap
