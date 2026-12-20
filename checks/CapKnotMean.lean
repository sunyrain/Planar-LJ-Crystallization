import CapKnotMeanLine
import CapSliceTarget
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Knothe
open Smooth Quant Slice
open Body
open scoped ContDiff

variable {E K : Set Pt} {g l : ℝ → ℝ} {a b τ : ℝ} {w : Pt → ℝ}
  {T L R : Pt → Pt} {u v : Pt} {t : ℝ}

namespace Source
variable (hf : Source E)
include hf

theorem mean_shift (hk : Source K) (hg : Target (width K) (low K) (high K))
    (ht : 0 < τ) (he : volume.real K = τ^2 * volume.real E) {d : ℝ}
    (hd : ∀ᵐ p ∂volume.restrict E,
      move (density E τ) (width K) (low K) (high K) p.2 = τ*p.2+d) :
    d = centerY K - τ*centerY E := by
  let T := move (density E τ) (width K) (low K) (high K)
  have heq := hf.scaled_eq (hk.width_integral.trans he)
  have hm : Measurable T := (hg.move_continuous (hf.scaled τ)).measurable
  have h : τ^2 * (∫ p in E, T p.2) = ∫ p in K, p.2 := by
    rw [hf.snd_integral hm,hk.snd_integral (w:=fun x => x) measurable_id]
    have hh := hg.move_integral (hf.scaled τ) heq (w:=id) measurable_id
    simp only [density,mul_assoc,integral_const_mul,id_eq] at hh
    exact hh
  have hc : IntegrableOn (fun _ => d) E := integrableOn_const hf.bounded.measure_lt_top.ne
  rw [integral_congr_ae (show (fun p : Pt => T p.2) =ᵐ[volume.restrict E]
      (fun p => τ*p.2+d) from hd),integral_add (hf.snd_integrable.const_mul τ) hc,
      integral_const_mul,setIntegral_const,smul_eq_mul] at h
  rw [centerY,centerY,he,← h]
  field_simp [hf.pos.ne']
  ring

variable (hk : IsCompact K) (hc : Convex ℝ K) (hsym : ∀ p ∈ K, -p ∈ K)
  (ht : 0 < τ) (he : volume.real K = τ^2 * volume.real E)
  (hSpeed : ∀ᵐ y, 0 < width E y →
    speed (density E τ) (width K) (low K) (high K) y = τ)
  (hFill : ∀ᵐ y, 0 < cum (width E) y → cum (width E) y < volume.real E → 0 < width E y)
include hk hc ht he hSpeed hFill

theorem centered : ∀ᵐ p ∂volume.restrict E,
    move (density E τ) (width K) (low K) (high K) p.2 =
      τ*(p.2-centerY E)+centerY K := by
  have ha : 0 < volume.real K := he.symm ▸ mul_pos (pow_pos ht _) hf.pos
  have hg := Slice.target hk hc ha
  have hK : Source K := ⟨hk.measurableSet,hk.isBounded,ha⟩
  obtain ⟨d,hd⟩ := hf.affine_fibres hg (hK.width_integral.trans he) hSpeed hFill
  have hh := hf.mean_shift hK hg ht he hd
  filter_upwards [hd] with p hp
  rw [hp,hh]
  ring

theorem center_range : ∀ᵐ p ∂volume.restrict E,
    τ*(p.2-centerY E)+centerY K ∈ Set.Icc (low K) (high K) := by
  have ha : 0 < volume.real K := he.symm ▸ mul_pos (pow_pos ht _) hf.pos
  filter_upwards [hf.centered hk hc ht he hSpeed hFill] with p hp
  rw [← hp]
  exact (Slice.target hk hc ha).move_mem _ _

include hsym in
theorem center_bound : ∀ᵐ p ∂volume.restrict E, τ*(p.2-centerY E) ≤ high K := by
  filter_upwards [hf.center_range hk hc ht he hSpeed hFill] with p hp
  rw [centerY_zero hsym,add_zero] at hp
  exact hp.2

end Source

end PlanarLJ.Cap.Knothe
