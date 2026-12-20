import CapCountAlign
import CapCountFrame
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Count

open Smooth Push.Chain Metric
open scoped ContDiff
open Classical

variable {B : Bulk ℝ} {S : Surface ℝ} {u : Pt} {μ : Measure Pt}
  {z : Pt → Pt} {G : Gradient μ z} {I : Interface G}

theorem solid_target (hu : unit u) (ht : z =ᵐ[volume] target B S u) :
    solid z =ᵐ[volume] Set.indicator {x | crystal B Real.sqrt S.c S.A u x} (fun _ => (1:ℝ)) := by
  filter_upwards [ht] with x hx
  change norm2 (z x) = _
  rw [hx,target]
  by_cases h : crystal B Real.sqrt S.c S.A u x
  · simpa only [Set.indicator,Set.mem_setOf_eq,h,if_true] using (show norm2 (phase u) = 1 from phase_unit hu)
  simp [Set.indicator,h,norm2,origin,dot]

private theorem pure_near {f g : Pt → ℝ} {p : Pt} {d : ℝ}
    (hf : f =ᵐ[volume] g) (hg : ∀ᶠ y in 𝓝 p, g y = d) : Pure f p d := by
  obtain ⟨r,hr,hg⟩ := Metric.mem_nhds_iff.mp hg
  intro δ hd
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)] with s hs
  have h : (∫ x in closedBall p s, |f x-d|) = ∫ _ in closedBall p s, (0:ℝ) := by
    apply setIntegral_congr_ae measurableSet_closedBall
    filter_upwards [hf] with x hx hxs
    have he : g x = d := hg (closedBall_subset_ball hs hxs)
    rw [hx,he,sub_self,abs_zero]
  rw [h,integral_zero]
  positivity

variable [IsFiniteMeasure μ]

/-- The limiting wall cannot charge a point lying strictly inside
or strictly outside the selected crystal, even for a rough representative. -/
theorem wall_support (hf : Continuum.Field B I) (hu : unit u)
    (ht : z =ᵐ[volume] target B S u) :
    I.perimeter (frontier {x | crystal B Real.sqrt S.c S.A u x})ᶜ = 0 := by
  let K := {x | crystal B Real.sqrt S.c S.A u x}
  obtain ⟨_,_,_,hz⟩ := hf.bounded
  have hi := (bounded_parts hz hf.integrable).2.2
  have he := solid_target hu ht
  change I.perimeter {x | ¬x ∈ frontier K} = 0
  apply ae_iff.mp
  filter_upwards [I.no_pure hi (by norm_num : (0:ℝ) ≠ 1/2),
    I.no_pure hi (by norm_num : (1:ℝ) ≠ 1/2)] with x h₀ h₁
  constructor
  · by_contra hx
    apply h₀
    apply pure_near he
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
    exact Set.indicator_of_notMem (fun h => hy (subset_closure h)) _
  intro hx
  apply h₁
  apply pure_near he
  filter_upwards [mem_interior_iff_mem_nhds.mp hx] with y hy
  exact Set.indicator_of_mem hy _

/-- The aligned square density excludes atoms for every bounded
profile, without requiring a selected phase or a convex support. -/
theorem wall_diffuse (hf : Continuum.Field B I) : NoAtoms I.perimeter := by
  haveI := hf.finite
  haveI : IsFiniteMeasure I.perimeter := by unfold Interface.perimeter; infer_instance
  have ha : ∀ᵐ x ∂I.perimeter, I.perimeter {x} = 0 := by
    filter_upwards [hf.regular] with x hx
    obtain ⟨hn,_,hd⟩ := hx
    by_contra hh
    have hpos : 0 < I.perimeter.real {x} := ENNReal.toReal_pos hh (measure_ne_top _ _)
    have h : Tendsto (fun r : ℝ => 24*r) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds
      have ht : Continuous (fun r : ℝ => 24*r) := by fun_prop
      simpa using ht.tendsto (0:ℝ)
    apply hpos.not_ge
    apply ge_of_tendsto h
    filter_upwards [self_mem_nhdsWithin,hd.small_ball] with r hr hh'
    change 0 < r at hr
    have hm : I.perimeter.real {x} ≤ I.perimeter.real (closedBall x r) :=
      measureReal_mono (Set.singleton_subset_iff.mpr (mem_closedBall_self hr.le))
    exact hm.trans hh'
  constructor
  intro x
  by_contra hx
  exact hx (measure_mono_null (Set.singleton_subset_iff.mpr hx) (ae_iff.mp ha))

/-- The perimeter with its outward normal represents minus the gradient
of the selected crystal indicator, on every smooth compactly supported test. -/
theorem wall_normal (hf : Continuum.Field B I) (hu : unit u)
    (ht : z =ᵐ[volume] target B S u) (v : Pt) {φ : Pt → ℝ} (hφ : Test φ) :
    (∫ x in {x | crystal B Real.sqrt S.c S.A u x}, diff v φ x) =
      ∫ x, φ x * dot v (I.normal x) ∂I.perimeter := by
  have he := solid_target hu ht
  have hs := (crystal_body B S u).1.measurableSet
  have hh : (∫ x in {x | crystal B Real.sqrt S.c S.A u x}, diff v φ x) =
      ∫ x, solid z x * diff v φ x := by
    rw [← integral_indicator hs]
    apply integral_congr_ae
    filter_upwards [he] with x hx
    rw [hx,← Set.indicator_mul_left]
    simp only [one_mul]
  rw [hh,(Calibration.solid_slope hf).direction v _ hφ,I.perimeter_eq]
  change _ = ∫ x, φ x * dot v (I.normal x)
    ∂(μ.withDensity (fun x => ENNReal.ofReal (Square.weight I x)))
  rw [integral_withDensity_eq_integral_toReal_smul (Square.weight_measurable I).ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [I.inactive,I.size_eq] with x hi hsz
  rw [ENNReal.toReal_ofReal (Square.weight_nonneg I x),smul_eq_mul]
  by_cases h : x ∈ I.rim
  · rw [Square.weight,← hsz h,Interface.normal,dot]
    by_cases h₀ : G.size x = 0
    · have hi := hsz h
      rw [h₀,eq_comm,Real.sqrt_eq_zero (by positivity)] at hi
      have ha : I.x.d x = 0 := by nlinarith only [hi,sq_nonneg (I.y.d x)]
      have hb : I.y.d x = 0 := by nlinarith only [hi,sq_nonneg (I.x.d x)]
      simp [h₀,ha,hb]
    simp only
    field_simp
  simp [Square.weight,(hi h).1,(hi h).2]

end PlanarLJ.Cap.Count
