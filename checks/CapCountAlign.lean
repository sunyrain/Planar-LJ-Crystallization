import CapCountCenter
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap
namespace Count
open Smooth Classical
variable {B : Bulk ℝ} {J : KernelData B} {S : Surface ℝ} {F : ℕ → ℝ}
  {X : ℕ → Config ℝ} {h : ℕ → ℕ} {p : ℕ → Pt} {Y : ℕ → Layer} {u : Pt} {e : ℝ}
  {Λ μ : Measure Pt} {z : Pt → Pt}

/-- The exact centred target in the original joint coordinates. -/
def target (B : Bulk ℝ) (S : Surface ℝ) (u x : Pt) :=
  if crystal B Real.sqrt S.c S.A u x then phase u else origin

theorem target_integrable (B : Bulk ℝ) (S : Surface ℝ) (u : Pt) :
    Integrable (target B S u) := by
  have hk := (crystal_body B S u).1
  have hi : IntegrableOn (fun _ => phase u) {x | crystal B Real.sqrt S.c S.A u x} volume :=
    integrableOn_const hk.measure_lt_top.ne
  have hd := (integrable_indicator_iff hk.measurableSet).mpr hi
  exact hd

private theorem test_coord (ha : Aligned B S X h p u)
    (φ : Pt → ℝ) (ho : φ origin = 0)
    (hl : ∀ a b, |φ a-φ b| ≤ Real.sqrt (d2 a b)) (hi : Integrable (φ ∘ z))
    (ht : Integrable (φ ∘ target B S u))
    (hs : Tendsto (fun j => separation (φ ∘ label Real.sqrt (h j) (p j) (X (h j)))
      (φ ∘ z)) atTop (𝓝 0)) :
    φ ∘ z =ᵐ[volume] φ ∘ target B S u := by
  obtain ⟨hk,hv⟩ := crystal_body B S u
  have hf (x : Pt) : |φ x| ≤ ‖asComplex x‖ := by
    have hh := hl x origin
    rw [ho,sub_zero,← complex_dist,show asComplex origin = 0 from rfl,sub_zero] at hh
    exact hh
  have hg (j) := tag_integrable (h j) (p j) (X (h j)) φ ho hf
  apply tendstoInMeasure_ae_unique (in_measure hg hi hs)
  refine in_measure hg ht (tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds ha (fun _ => integral_nonneg fun _ => abs_nonneg _) ?_)
  intro j
  have hr := error_regular hk hv (h j) (p j) (X (h j)) u
  have he := tendsto_nhds_unique (limit_iff.mp (quad_limit hr))
    (limit_iff.mp (error_limit hk hv (h j) (p j) (X (h j)) u))
  dsimp only
  rw [← he]
  apply integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) (regular_integrable hr)
  exact Eventually.of_forall fun _ => hl _ _

theorem identifies (ha : Aligned B S X h p u)
    (hc : Converges (fun j => label Real.sqrt (h j) (p j) (X (h j))) z) :
    z =ᵐ[volume] target B S u := by
  have ht := target_integrable B S u
  have h₁ := test_coord ha Prod.fst rfl (fun a b => by
    rw [← complex_dist]; exact Complex.abs_re_le_norm (asComplex a - asComplex b)) hc.regular.fst ht.fst hc.first
  have h₂ := test_coord ha Prod.snd rfl (fun a b => by
    rw [← complex_dist]; exact Complex.abs_im_le_norm (asComplex a - asComplex b)) hc.regular.snd ht.snd hc.second
  exact (h₁.and h₂).mono fun _ hx => Prod.ext hx.1 hx.2

end Count

end PlanarLJ.Cap
