import CapWindows
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap

variable {B : Bulk ℝ} {Y : ℕ → Layer} {w : Window}
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {U : ℝ → Set Pt}

def cutCost (Z : Layer) (B : Bulk ℝ) (U : ℝ → Set Pt) (s : ℝ) :=
  Z.testEnergy B (fun x => {t | x ∈ U t}.indicator (fun _ => (1:ℝ)) s)

/-- The averaging law acts on the signed rows before comparison.
Only the sets of parameters containing a given point have to be measurable. -/
theorem cut_mean (Z : Layer) (B : Bulk ℝ)
    (hm : ∀ x, MeasurableSet {s | x ∈ U s})
    (hw : ∀ x, μ.real {s | x ∈ U s} = w.weight x) :
    Integrable (cutCost Z B U) μ ∧
    ∫ s, cutCost Z B U s ∂μ = Z.testEnergy B w.weight := by
  let a := fun x => vsum Z.X (pair B x)/2 - eStar B
  let f := fun x s => {t | Z.point x ∈ U t}.indicator (fun _ => (1:ℝ)) s * a x
  have hi (x) : Integrable (f x) μ :=
    ((integrable_const _).indicator (hm _)).mul_const _
  have aux (X : Config ℝ) : Integrable (fun s => vsum X fun x => f x s) μ ∧
      ∫ s, (vsum X fun x => f x s) ∂μ = vsum X (fun x => w.weight (Z.point x) * a x) := by
    induction X with
    | nil => simp [vsum]
    | cons x X ih =>
      refine ⟨(hi x).add ih.1,?_⟩
      simp only [vsum,List.foldr_cons] at ih ⊢
      rw [integral_add (hi x) ih.1,ih.2]
      simp [f,integral_mul_const,integral_indicator_const _ (hm _),hw]
  refine ⟨(aux Z.X).1.const_mul Z.ε,?_⟩
  unfold cutCost Layer.testEnergy
  rw [integral_const_mul]
  exact congrArg (Z.ε * ·) (aux Z.X).2

/-- A pointwise replacement and an averaged error suffice. No measurable
selection of the replacement configurations is required. -/
theorem fits_of_mean (hm : ∀ x, MeasurableSet {s | x ∈ U s})
    (hw : ∀ x, μ.real {s | x ∈ U s} = w.weight x)
    (rep : ∀ d : ℝ, 0 < d → ∀ᶠ j in atTop, ∃ err : ℝ → ℝ,
      Integrable err μ ∧ (∫ s, err s ∂μ) ≤ w.slack + d ∧
      ∀ᵐ s ∂μ, ∃ p : Patch B w.ν, w.r ≤ (Y j).ε*p.l ∧
        (Y j).ε*p.q ≤ cutCost (Y j) B U s + err s) :
    Fits B Y w := by
  intro δ hd
  filter_upwards [rep (δ/2) (by positivity)] with j hj
  obtain ⟨err,hi,he,hp⟩ := hj
  obtain ⟨hq,havg⟩ := cut_mean (Y j) B hm hw
  by_contra! h
  let b := (Y j).testEnergy B w.weight + w.slack + δ
  have hn : (fun _ => b) ≤ᶠ[ae μ] (fun s => cutCost (Y j) B U s + err s) := by
    filter_upwards [hp] with s hs
    obtain ⟨p,hl,hq'⟩ := hs
    exact (h p hl).le.trans hq'
  have hle := integral_mono_ae (integrable_const _) (hq.add hi) hn
  rw [integral_const,measureReal_univ_eq_one,one_smul,integral_add' hq hi,havg] at hle
  unfold b at hle
  linarith only [hd,hle,he]

def uniformCut : Measure ℝ := volume.restrict (Set.Icc (0:ℝ) 1)

instance uniform_probability : IsProbabilityMeasure uniformCut := by
  constructor
  simp [uniformCut,Real.volume_Icc]

/-- For a piecewise linear square mask this is the square of side
r(1 + η√s), up to events of probability zero. -/
def nested (w : Window) (s : ℝ) := {x | (1-w.mask.f x)^2 ≤ s}

theorem nested_weight (w : Window) (x : Pt) :
    uniformCut.real {s | x ∈ nested w s} = w.weight x := by
  have hl : (0:ℝ) ≤ (1-w.mask.f x)^2 := sq_nonneg _
  have hh : (1-w.mask.f x)^2 ≤ 1 := by
    obtain ⟨ha,hb⟩ := w.mask.range x
    nlinarith
  change uniformCut.real (Set.Ici ((1-w.mask.f x)^2)) = _
  have hi : Set.Ici ((1-w.mask.f x)^2) ∩ Set.Icc (0:ℝ) 1 =
      Set.Icc ((1-w.mask.f x)^2) 1 :=
    Set.ext fun _ => ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hl.trans h.1,h.2⟩⟩
  rw [Measure.real,uniformCut,Measure.restrict_apply measurableSet_Ici,
    hi,Real.volume_Icc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hh)]
  rfl

theorem fits_of_nested
    (rep : ∀ d : ℝ, 0 < d → ∀ᶠ j in atTop, ∃ err : ℝ → ℝ,
      Integrable err uniformCut ∧ (∫ s, err s ∂uniformCut) ≤ w.slack + d ∧
      ∀ᵐ s ∂uniformCut, ∃ p : Patch B w.ν, w.r ≤ (Y j).ε*p.l ∧
        (Y j).ε*p.q ≤ cutCost (Y j) B (nested w) s + err s) :
    Fits B Y w :=
  fits_of_mean (U := nested w) (fun _ => measurableSet_Ici) (nested_weight w) rep

end PlanarLJ.Cap
