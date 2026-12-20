import GaussPoisson
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

open FourierTransform
variable {α : Type} [MeasurableSpace α] {μ : Measure α} {a z : α → ℂ}

structure TransformPair (b : ℝ) (H V : ℝ → ℝ) : Prop where
  cont : Continuous (radial H)
  int : Integrable (radial H)
  spectrum : Integrable (fun ξ : Pt => physical b V (norm2 ξ)) volume
  forward : 𝓕 (radial H) = radial (physical b V)
  dilate : AllDilations H V

theorem TransformPair.add {b : ℝ} {H V H' V' : ℝ → ℝ}
    (h : TransformPair b H V) (g : TransformPair b H' V') :
    TransformPair b (H + H') (V + V') := by
  have he : radial (H + H') = radial H + radial H' := by
    ext z; simp [radial]
  constructor
  · rw [he]; exact h.cont.add g.cont
  · rw [he]; exact h.int.add g.int
  · simp only [physical,Pi.add_apply,mul_add]
    exact h.spectrum.add g.spectrum
  · rw [he]
    funext w
    have hadd : 𝓕 (radial H + radial H') w = 𝓕 (radial H) w + 𝓕 (radial H') w := by
      simp only [Real.fourierIntegral_eq',Pi.add_apply,smul_add]
      exact integral_add (oscill_int h.int w) (oscill_int g.int w)
    rw [hadd,h.forward,g.forward]
    simp [radial,physical,mul_add]
  · intro t ht
    have hd := (h.dilate t ht).add (g.dilate t ht)
    rw [add_zero] at hd
    simp only [Pi.add_apply,mul_add,add_sub_add_comm]
    exact hd

theorem Admissible.pair [SFinite μ] (h : Admissible μ a z) (hs : Sector μ z)
    {B : Bulk ℝ} (hb : B.correct) :
    TransformPair B.b (values μ a z) (values μ (dualAmp B.b a z) (partner B.b ∘ z)) :=
  ⟨h.radial_cont,h.radial_int,h.physical_int hs hb.1,h.real_transform hb.1,
    fun _ ht => h.dilation hs hb ht⟩

theorem Sector.dual (h : Sector μ z) {b : ℝ} (hb : 0 < b)
    (hz : ∀ᵐ x ∂μ, 0 < (z x).re) : Sector μ (partner b ∘ z) := by
  obtain ⟨C,hC⟩ := h
  refine ⟨C,?_⟩
  filter_upwards [hC,hz] with x hx hp
  have hn := norm_pos_iff.mpr (nz hp)
  rw [Function.comp_apply,partner_re,partner,norm_div,norm_one,norm_mul,norm_pow,
    Complex.norm_of_nonneg hb.le]
  field_simp
  exact hx

theorem Admissible.reverse [SFinite μ] (h : Admissible μ a z) (hs : Sector μ z)
    {B : Bulk ℝ} (hb : B.correct) :
    TransformPair B.b (values μ (dualAmp B.b a z) (partner B.b ∘ z)) (values μ a z) := by
  have hd := (h.dual hs hb.1).pair (hs.dual hb.1 h.pos) hb
  suffices values μ (dualAmp B.b (dualAmp B.b a z) (partner B.b ∘ z))
      (partner B.b ∘ (partner B.b ∘ z)) = values μ a z by rwa [this] at hd
  funext s
  unfold values mix
  congr 1
  apply integral_congr_ae
  filter_upwards [h.pos] with x hx
  have hn := nz hx
  have hb' : (B.b:ℂ) ≠ 0 := by exact_mod_cast hb.1.ne'
  simp only [dualAmp,Function.comp_apply,partner]
  congr 1
  · field_simp
  congr 1
  field_simp

end PlanarLJ.Spectral
