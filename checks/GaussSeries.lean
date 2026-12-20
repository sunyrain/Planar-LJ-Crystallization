import GaussDiff
import GaussBand
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

/-- A point frequency if t = 0, a linearly weighted band if r = 0. -/
structure Segment where
  k : ℝ
  r : ℝ
  t : ℝ
  n : ℝ
  A : ℂ
  D : ℂ
  damping : 0.34 ≤ k ∧ k ≤ 0.54
  width : |r| + |t| ≤ 5/6

namespace Segment
variable (L : Segment)

def y (u : ℝ) := L.r + L.t*u
def amp (u : ℝ) := (L.A + L.D*(1-(u:ℂ))) * phase (L.y u) (-L.n)
def cost := ‖L.A‖ + ‖L.D‖
def term (s : ℝ) := ∫ u, L.amp u * atom (L.k - Complex.I * L.y u) s ∂smallMeasure

theorem bounds {u : ℝ} (hu : u ∈ Set.Ioc (0:ℝ) 1) :
    |L.y u| ≤ 5/6 ∧ ‖L.amp u‖ ≤ L.cost := by
  constructor
  · apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_pos hu.1]
    exact (add_le_add_left (mul_le_of_le_one_right (abs_nonneg _) hu.2) _).trans L.width
  have hp : ‖phase (L.y u) (-L.n)‖ = 1 := by
    rw [phase,phi,mul_right_comm,← Complex.ofReal_mul,Complex.norm_exp_ofReal_mul_I]
  rw [amp,norm_mul,hp,mul_one]
  apply (norm_add_le _ _).trans
  rw [norm_mul,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_of_nonneg (sub_nonneg.mpr hu.2)]
  exact add_le_add_left (mul_le_of_le_one_right (norm_nonneg _) (by linarith [hu.1])) _

end Segment

variable {ι : Type} [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]

def linesMeasure (ι : Type) [MeasurableSpace ι] : Measure (ι × ℝ) :=
  Measure.count.prod smallMeasure

instance : IsFiniteMeasure smallMeasure := by unfold smallMeasure; infer_instance

omit [Countable ι] [MeasurableSingletonClass ι] in
theorem lines_ae : ∀ᵐ p ∂linesMeasure ι, p.2 ∈ Set.Ioc (0:ℝ) 1 :=
  Measure.quasiMeasurePreserving_snd.ae small_pos

private theorem amp_meas (L : ι → Segment) :
    Measurable (fun p : ι × ℝ => (L p.1).amp p.2) :=
  measurable_from_prod_countable_right fun _ =>
    Continuous.measurable (by unfold Segment.amp Segment.y phase phi; fun_prop)

def series (L : ι → Segment) (hl : Summable (fun i => (L i).cost)) : Frequencies where
  Ω := ι × ℝ
  μ := linesMeasure ι
  sf := by unfold linesMeasure; infer_instance
  a := fun p => (L p.1).amp p.2
  k := fun p => (L p.1).k
  y := fun p => (L p.1).y p.2
  ma := amp_meas L
  meas_k := (measurable_of_countable (fun i => (L i).k)).comp measurable_fst
  my := measurable_from_prod_countable_right fun _ =>
    Continuous.measurable (by unfold Segment.y; fun_prop)
  int := by
    have hg : Integrable (fun i => (L i).cost) Measure.count :=
      integrable_count_iff.mpr hl.norm
    apply (hg.comp_fst smallMeasure).mono'
    · exact (amp_meas L).aestronglyMeasurable
    filter_upwards [lines_ae (ι := ι)] with p hp
    exact ((L p.1).bounds hp).2
  band := by
    filter_upwards [lines_ae (ι := ι)] with p hp
    exact ⟨(L p.1).damping.1,(L p.1).damping.2,((L p.1).bounds hp).1⟩

theorem series_value (L : ι → Segment) (hl : Summable (fun i => (L i).cost))
    {s : ℝ} (hs : 0 ≤ s) : (series L hl).U s = (∑' i, (L i).term s).re := by
  let f := fun p : ι × ℝ => (L p.1).amp p.2 *
    atom ((L p.1).k - Complex.I * (L p.1).y p.2) s
  have hi : Integrable f (Measure.count.prod smallMeasure) :=
    (series L hl).admissible.at_s hs
  change (∫ p, f p ∂Measure.count.prod smallMeasure).re = _
  rw [integral_prod f hi,integral_countable' hi.integral_prod_left]
  simp [Measure.real,Segment.term,f]

end PlanarLJ.Spectral
