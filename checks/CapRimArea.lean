import CapRimView
import CapWindowArea
import CapTagLimit
noncomputable section
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
namespace PlanarLJ.Cap.Rim

section
open Classical
variable {r R δ : ℝ} {m : ℕ} {z Z : Pt → Pt} {Y : Layer} {S : Finset Pt} {M U : Set Pt}

theorem axial_count (hr : 10*pitch m ≤ R) (hS : S ⊆ master R m)
    (hs : ∀ c ∈ S, |c.1| ≤ 2) : (S.card:ℝ) ≤ 576*R/pitch m := by
  have h (x) (hx : x ∈ S.toList) := mem_master.mp (hS (Finset.mem_toList.mp hx))
  have hsep : Sep (1/2) S.toList := by
    refine ⟨S.nodup_toList,?_⟩
    intro x hx y hy hn
    exact le_trans (by norm_num) (ticks_d2 ⟨(h _ hx).1,(h _ hx).2.1⟩
      ⟨(h _ hy).1,(h _ hy).2.1⟩ hn)
  have hw : 1 ≤ 2*R/pitch m := (le_div_iff₀ (pitch_pos m)).mpr
    (by linarith [pitch_pos m])
  rw [← Finset.length_toList]
  apply le_trans _ (show 144*2*(2*R/pitch m) ≤ 576*R/pitch m by exact le_of_eq (by ring))
  apply box_bound basic_axes 0 0 (by norm_num) hw _ hsep
  intro x hx
  rw [sub_zero,sub_zero]
  exact ⟨hs _ (Finset.mem_toList.mp hx),(h _ hx).2.2.2⟩

def deviation (Z z : Pt → Pt) :=
  Smooth.separation (Prod.fst ∘ Z) (Prod.fst ∘ z) +
  Smooth.separation (Prod.snd ∘ Z) (Prod.snd ∘ z)

namespace View
variable (V : View)

theorem probe_area (Y : Layer) (hS : S ⊆ master R m) :
    volume.real (⋃ c ∈ S, V.probe Y m c) = S.card*(Y.ε*pitch m)^2/16 := by
  have hd : (↑S : Set Pt).PairwiseDisjoint (V.probe Y m) := by
    intro c hc d hd h
    exact V.probe_disjoint (hS hc) (hS hd) h Y
  rw [measureReal_biUnion_finset hd (fun _ _ => measurableSet_closedBall)
    (fun _ _ => (isCompact_closedBall _ _).measure_lt_top.ne)]
  have hh := mul_pos Y.pos (pitch_pos m)
  simp only [probe,Window.square_area _ (by positivity : 0 ≤ Y.ε*pitch m/8),
    Finset.sum_const,nsmul_eq_mul]
  ring

theorem model_integrable (r : ℝ) : IntegrableOn V.model (Metric.closedBall V.p (8*r)) := by
  have hc : Continuous (fun x => (V.image x).1) := by
    simp only [image,axes,dot,cross,csub]
    fun_prop
  have hm := (isOpen_lt hc (continuous_const (y:=(0:ℝ)))).measurableSet
  have he : V.model = {x | (V.image x).1 < 0}.indicator (fun _ => sixth V.e) := by
    ext x <;> simp [model,Set.indicator,origin] <;> split <;> rfl
  rw [he]
  exact (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne).indicator hm

theorem loss_control (hz : Integrable z) (hZ : Integrable Z) (hδ : 0 < δ)
    (hU : IsCompact U) (hm : MeasurableSet M) (hM : volume M < ⊤)
    (hin : U ⊆ Metric.closedBall V.p (8*r))
    (h : ∀ᵐ x, x ∈ U → x ∉ M → δ ≤ dist (Z x) (V.model x)) :
    volume.real U*δ ≤ volume.real M*δ + deviation Z z + V.loss z r := by
  let E := Metric.closedBall V.p (8*r)
  let f := fun x => |(Z x).1-(z x).1|
  let g := fun x => |(Z x).2-(z x).2|
  let w := E.indicator (fun x => dist (z x) (V.model x))
  have hf : Integrable f := (hZ.fst.sub hz.fst).abs
  have hg : Integrable g := (hZ.snd.sub hz.snd).abs
  have hw : Integrable w := by
    rw [show w = E.indicator (fun x => ‖z x-V.model x‖) by simp [w,dist_eq_norm]]
    exact (integrable_indicator_iff measurableSet_closedBall).mpr
      ((hz.integrableOn.sub (V.model_integrable r)).norm)
  have hMi : Integrable (M.indicator (fun _ => δ)) :=
    (integrable_indicator_iff hm).mpr (integrableOn_const hM.ne)
  have hUi : Integrable (U.indicator (fun _ => δ)) :=
    (integrable_indicator_iff hU.measurableSet).mpr (integrableOn_const hU.measure_lt_top.ne)
  have he : U.indicator (fun _ => δ) ≤ᵐ[volume]
      (M.indicator (fun _ => δ) + (f+g) + w) := by
    filter_upwards [h] with x hx
    have h₁ : 0 ≤ f x := abs_nonneg _
    have h₂ : 0 ≤ g x := abs_nonneg _
    have h₃ : 0 ≤ w x := Set.indicator_nonneg (fun _ _ => dist_nonneg) _
    have h₄ : 0 ≤ M.indicator (fun _ => δ) x := Set.indicator_nonneg (fun _ _ => hδ.le) _
    simp only [Pi.add_apply]
    by_cases hu : x ∈ U
    · rw [Set.indicator_of_mem hu]
      by_cases hm' : x ∈ M
      · rw [Set.indicator_of_mem hm']; linarith only [h₁,h₂,h₃]
      have hh : dist (Z x) (z x) ≤ f x+g x := by
        rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
        exact max_le (le_add_of_nonneg_right h₂) (le_add_of_nonneg_left h₁)
      have hw' : w x = dist (z x) (V.model x) := Set.indicator_of_mem (hin hu) _
      linarith only [hx hu hm',dist_triangle (Z x) (z x) (V.model x),hh,hw',h₄]
    rw [Set.indicator_of_notMem hu]
    linarith only [h₁,h₂,h₃,h₄]
  have hi := integral_mono_ae hUi ((hMi.add (hf.add hg)).add hw) he
  rw [integral_indicator_const _ hU.measurableSet,integral_add' (hMi.add (hf.add hg)) hw,
    integral_add' hMi (hf.add hg),integral_add' hf hg,integral_indicator_const _ hm,
    smul_eq_mul,smul_eq_mul,show (∫ x, w x) = V.loss z r from
      integral_indicator measurableSet_closedBall] at hi
  exact hi

end View
end


section
open Classical
variable {B : Bulk ℝ} {Y : Layer} {r R δ : ℝ} {m : ℕ} {z Z : Pt → Pt} {M : Set Pt}

namespace View
variable (V : View)

def rects (B : Bulk ℝ) (Y : Layer) (r : ℝ) (m : ℕ) :=
  rectangles m (spoiled B Y (V.capture Y) V.ν (r/Y.ε) m)

/-- Probes have disjoint interiors even when their parent tiles use
different parities. Tiles intersecting the flat interface are counted
separately. The estimate is uniform in the position of the cut. -/
theorem area (hr : 10*pitch m ≤ r/Y.ε)
    (hz : Integrable z) (hZ : Integrable Z) (hδ : 0 < δ)
    (hm : MeasurableSet M) (hM : volume M < ⊤)
    (h : ∀ᵐ x, x ∉ M →
      (dist (Z x) origin < δ → EmptyNear Y m (preimageY Y x)) ∧
      (dist (Z x) (sixth V.e) < δ → Matched B Y m V.e (preimageY Y x))) :
    Y.ε^2 * areaCost (V.rects B Y r m) * δ ≤
      36864*r*pitch m*Y.ε*δ + 1024*(volume.real M*δ + deviation Z z + V.loss z r) := by
  let S := spoiled B Y (V.capture Y) V.ν (r/Y.ε) m
  let N := S.filter (fun c => |c.1| ≤ 2)
  let F := S.filter (fun c => ¬|c.1| ≤ 2)
  let U := ⋃ c ∈ F, V.probe Y m c
  have hn (c) (hc : c ∈ N) := Finset.mem_filter.mp hc
  have hf (c) (hc : c ∈ F) := Finset.mem_filter.mp hc
  have hs : S ⊆ master (r/Y.ε) m := Finset.filter_subset _ _
  have hS : F ⊆ master (r/Y.ε) m := fun c hc => hs (hf c hc).1
  have hc : (S.card:ℝ) = N.card + (F.card:ℝ) := by
    exact_mod_cast (Finset.filter_card_add_filter_neg_card_eq_card (s:=S)
      (fun c => |c.1| ≤ (2:ℝ))).symm
  have h₁ : Y.ε^2 * ((N.card:ℝ)*(64*pitch m*pitch m)) * δ ≤
      36864*r*pitch m*Y.ε*δ := by
    have hh := axial_count hr (show N ⊆ master _ _ from fun c hc => hs (hn c hc).1)
      (fun c hc => (hn c hc).2)
    have he := Y.pos
    have hp := pitch_pos m
    apply mul_le_mul_of_nonneg_right _ hδ.le
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh
      (by positivity : 0 ≤ 64*pitch m*pitch m)) (sq_nonneg Y.ε)).trans
    exact le_of_eq (by field_simp; ring)
  have hU : IsCompact U := Finset.isCompact_biUnion _ (fun _ _ => isCompact_closedBall _ _)
  have hin : U ⊆ Metric.closedBall V.p (8*r) := by
    intro x hx
    obtain ⟨c,hc,hx⟩ := Set.mem_iUnion₂.mp hx
    exact V.probe_inside hr (hS hc) hx
  have h₂ : volume.real U*δ ≤ volume.real M*δ + deviation Z z + V.loss z r := by
    apply V.loss_control hz hZ hδ hU hm hM hin
    filter_upwards [h] with x hx
    intro hu hm
    obtain ⟨c,hc,hu⟩ := Set.mem_iUnion₂.mp hu
    obtain ⟨hc,ht⟩ := hf _ hc
    exact V.probe_mismatch hu (lt_of_not_ge ht) (Finset.mem_filter.mp hc).2 (hx hm).1 (hx hm).2
  rw [show volume.real U = _ from V.probe_area Y hS] at h₂
  rw [rects,rectangle_cost]
  change Y.ε^2 * ((S.card:ℝ)*(64*pitch m*pitch m))*δ ≤ _
  rw [hc]
  linarith only [h₁,h₂]

end View
end

section
variable {B : Bulk ℝ} {Y : ℕ → Layer} {Z : ℕ → Pt → Pt} {z : Pt → Pt}
variable {r η δ A : ℝ} {m : ℕ}

theorem deviation_zero (hz : Smooth.Converges Z z) :
    Tendsto (fun j => deviation (Z j) z) atTop (𝓝 0) := by
  simpa only [deviation,zero_add] using hz.first.add hz.second

namespace View
variable (V : View)

theorem area_limit (he : Tendsto (fun j => (Y j).ε) atTop (𝓝 0))
    (hz : Smooth.Converges Z z) (hi : ∀ᶠ j in atTop, Integrable (Z j))
    (hr : 0 < r) (hη : 0 < η) (hδ : 0 < δ)
    (hw : WindowsMatch B Y Z m V.e δ)
    (hl : 1024*V.loss z r ≤ δ*r*η*A) (d : ℝ) (hd : 0 < d) :
    ∀ᶠ j in atTop, (Y j).ε^2 * areaCost (V.rects B (Y j) r m) ≤ r*η*(A+d) := by
  have hp := pitch_pos m
  have ht : Tendsto (fun j => 36864*r*pitch m*(Y j).ε*δ + 1024*deviation (Z j) z)
      atTop (𝓝 0) := by
    simpa only [mul_zero,zero_mul,zero_add] using
      ((he.const_mul (36864*r*pitch m)).mul_const δ).add ((deviation_zero hz).const_mul 1024)
  filter_upwards [hi,he.eventually_lt_const (show 0 < r/(10*pitch m) by positivity),
      ht.eventually_lt_const (show 0 < δ*r*η*d/2 by positivity),
      hw (r*η*d/2048) (by positivity)] with j hi he ht h
  obtain ⟨M,hm,hM,hd',h⟩ := h
  have hr' : 10*pitch m ≤ r/(Y j).ε := (le_div_iff₀ (Y j).pos).mpr (by
    rw [mul_comm]
    exact ((lt_div_iff₀ (by positivity : 0 < 10*pitch m)).mp he).le)
  have hb := V.area hr' hz.regular hi hδ hm hM h
  apply le_of_mul_le_mul_right _ hδ
  linarith only [hb,ht,hl,mul_le_mul_of_nonneg_right hd' hδ.le]

end View
end

end PlanarLJ.Cap.Rim
