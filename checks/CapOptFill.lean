import CapOptFillStrip
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Optimum
open Smooth

open Knothe Slice Quant
open scoped ContDiff

open Fill

variable {E K D : Set Pt} {τ y : ℝ}

private theorem stronger (h : Sharp E K τ) (hd : Source D)
    (hlt : volume.real D < volume.real E) :
    ∃ a T, τ < a ∧ Drives D a T ∧ ∀ p, T p ∈ K := by
  have hk := h.target
  have ha : τ < Real.sqrt (volume.real K / volume.real D) := by
    apply Real.lt_sqrt_of_sq_lt
    rw [lt_div_iff₀ hd.pos,h.area]
    exact mul_lt_mul_of_pos_left hlt (pow_pos h.pos 2)
  have hg := convex_goal hk.compact hk.convex hk.positive
  refine ⟨_,_,ha,hg.drives hd (h.pos.trans ha) ?_,hg.mem hd⟩
  rw [width_integral hk.compact,Real.sq_sqrt (div_pos hk.positive hd.pos).le,
    div_mul_cancel₀ _ hd.pos.ne']

/-- A cut with positive mass on either side cannot have zero derivative
of cumulative mass. Each half could otherwise be transported to the
whole target at a strictly larger expansion rate, with vanishing cost
for joining the two transports. -/
theorem Sharp.no_flat (h : Sharp E K τ)
    (hl : 0 < cum (width E) y) (hu : cum (width E) y < volume.real E) :
    ¬ HasDerivAt (cum (width E)) 0 y := by
  intro hd
  have he := h.source
  let D (s : Bool) := E ∩ side s e₂ y
  have hi : IntegrableOn (fun _ => (1:ℝ)) E := integrableOn_const he.bounded.measure_lt_top.ne
  have hsum : volume.real (D true) + volume.real (D false) = volume.real E := by
    simpa only [setIntegral_const,smul_eq_mul,mul_one] using Source.split_integral hi e₂ y
  have heq : volume.real (D false) = cum (width E) y := area_lower he y
  have hL : Source (D false) := ⟨he.lower_meas e₂ y,
    he.bounded.subset Set.inter_subset_left,hl.trans_eq heq.symm⟩
  have hU : Source (D true) := ⟨he.upper_meas e₂ y,
    he.bounded.subset Set.inter_subset_left,by linarith only [hsum,heq,hu]⟩
  obtain ⟨a,T,ha,ht,hT⟩ := stronger h hU (by linarith only [hsum,hL.pos])
  obtain ⟨b,R,hb,hr,hR⟩ := stronger h hL (heq.trans_lt hu)
  have hh : 2*a*volume.real (D true) + 2*b*volume.real (D false) ≤ 2*τ*volume.real E := by
    apply le_of_tendsto ((charge_limit he hd hU ht).add (charge_limit he hd hL hr))
    apply Eventually.of_forall
    intro n
    have h₁ := scaled_bound hU ht (pane_test he y true n) (pane_nonneg E y true n)
    have h₂ := scaled_bound hL hr (pane_test he y false n) (pane_nonneg E y false n)
    have h₃ := h₁.add h₂
    have hc := h.ceiling h₃.meas (combo_mem h.target hT hR E y n) h₃.int h₃.weak
    rw [integral_add h₁.int.integrableOn h₂.int.integrableOn] at hc
    exact hc
  rw [← hsum,mul_add] at hh
  exact (add_lt_add (mul_lt_mul_of_pos_right (by linarith only [ha]) hU.pos)
    (mul_lt_mul_of_pos_right (by linarith only [hb]) hL.pos)).not_ge hh

/-- An optimum has positive horizontal slice length almost everywhere
between the essential lower and upper heights. -/
theorem Sharp.fill (h : Sharp E K τ) :
    ∀ᵐ y, 0 < cum (width E) y → cum (width E) y < volume.real E → 0 < width E y := by
  filter_upwards [ae_cum_deriv h.source.width_density.integrable] with y hd
  intro hl hu
  exact (width_nonneg E y).lt_of_ne fun he => h.no_flat hl hu (by rwa [he])

end PlanarLJ.Cap.Optimum
