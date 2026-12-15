import WindowAudit.Basic
import Mathlib.MeasureTheory.Measure.Real

/-! A direct compactification of finite free configurations. In each coordinate
    delete only gaps outside the union of forward intervals of length R.
    Short separations are unchanged. A shortened distance is still at least R. -/

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace WindowAudit
variable {n : ℕ}
abbrev Config (n : ℕ) := Fin n → P

def band (x : Fin n → ℝ) (R : ℝ) := ⋃ i, Set.Icc (x i) (x i+R)
def squeeze (x : Fin n → ℝ) (R t : ℝ) :=
  volume.real (band x R ∩ Set.Iic t)

private theorem band_finite (x : Fin n → ℝ) (R : ℝ) : volume (band x R) < ∞ := by
  have h := measure_biUnion_lt_top (μ := volume)
    (f := fun i => Set.Icc (x i) (x i+R)) (Set.finite_univ)
    (fun _ _ => measure_Icc_lt_top)
  simpa [band] using h

theorem squeeze_bounds (x : Fin n → ℝ) {R : ℝ} (hr : 0 ≤ R) (t : ℝ) :
    0 ≤ squeeze x R t ∧ squeeze x R t ≤ n*R := by
  refine ⟨ENNReal.toReal_nonneg, (measureReal_mono Set.inter_subset_left
    (band_finite x R).ne).trans ?_⟩
  apply (measureReal_iUnion_fintype_le (μ := volume)
    (fun i => Set.Icc (x i) (x i+R))).trans
  simp [Real.volume_real_Icc,hr]

theorem squeeze_step (x : Fin n → ℝ) {R : ℝ} (hr : 0 ≤ R)
    {i j : Fin n} (h : x i ≤ x j) :
    min R (x j-x i) ≤ squeeze x R (x j) - squeeze x R (x i) ∧
    squeeze x R (x j) - squeeze x R (x i) ≤ x j-x i := by
  let A := band x R ∩ Set.Iic (x i)
  let B := band x R ∩ Set.Ioc (x i) (x j)
  have ha : MeasurableSet (band x R) := MeasurableSet.iUnion (fun i => measurableSet_Icc)
  have hb : volume B ≠ ∞ :=
    (lt_of_le_of_lt (measure_mono Set.inter_subset_left) (band_finite x R)).ne
  have hdis : Disjoint A B := by
    exact Set.disjoint_left.mpr fun _ hp hq => not_lt_of_ge hp.2 hq.2.1
  have hu : band x R ∩ Set.Iic (x j) = A ∪ B := by
    ext t
    simp only [A,B,Set.mem_inter_iff,Set.mem_union,Set.mem_Iic,Set.mem_Ioc]
    rcases le_or_gt t (x i) with ht|ht
    · simp [ht,ht.trans h]
    · simp [ht,ht.not_ge]
  have he : squeeze x R (x j) - squeeze x R (x i) = volume.real B := by
    unfold squeeze
    rw [hu,measureReal_union hdis (ha.inter measurableSet_Ioc)
      (lt_of_le_of_lt (measure_mono Set.inter_subset_left) (band_finite x R)).ne hb]
    unfold A;ring
  rw [he]
  constructor
  · have hs : Set.Ioc (x i) (x i + min R (x j-x i)) ⊆ B := by
      intro t ht
      obtain ⟨h0,h1⟩ := ht
      refine ⟨Set.mem_iUnion.mpr ⟨i,h0.le,?_⟩,h0,?_⟩
      · linarith [min_le_left R (x j - x i)]
      · linarith [min_le_right R (x j - x i)]
    have hle := measureReal_mono hs hb
    rwa [Real.volume_real_Ioc_of_le (le_add_of_nonneg_right (le_min hr (sub_nonneg.mpr h))),
      add_sub_cancel_left] at hle
  · rw [← Real.volume_real_Ioc_of_le h]
    exact measureReal_mono Set.inter_subset_right (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)

theorem squeeze_sq (x : Fin n → ℝ) {R : ℝ} (hr : 0 ≤ R) (i j : Fin n) :
    let y := fun k => squeeze x R (x k)
    (y i-y j)^2 ≤ (x i-x j)^2 ∧ ((y i-y j)^2 = (x i-x j)^2 ∨ R^2 ≤ (y i-y j)^2) := by
  let y := fun k => squeeze x R (x k)
  have aux (u v : Fin n) (h : x v ≤ x u) :
      (y u-y v)^2 ≤ (x u-x v)^2 ∧ ((y u-y v)^2 = (x u-x v)^2 ∨ R^2 ≤ (y u-y v)^2) := by
    obtain ⟨a,c⟩ := squeeze_step x hr h
    change min R (x u-x v) ≤ y u-y v at a
    change y u-y v ≤ x u-x v at c
    refine ⟨pow_le_pow_left₀ ((le_min hr (sub_nonneg.mpr h)).trans a) c 2,?_⟩
    rcases le_total R (x u-x v) with ht|ht
    · rw [min_eq_left ht] at a
      exact Or.inr (pow_le_pow_left₀ hr a 2)
    · rw [min_eq_right ht] at a
      exact Or.inl (congrArg (fun t : ℝ => t^2) (le_antisymm c a))
  rcases le_total (x j) (x i) with h|h
  · exact aux i j h
  · have ht := aux j i h
    rw [sub_sq_comm (y j),sub_sq_comm (x j)] at ht
    exact ht

def compress (X : Config n) (R : ℝ) : Config n := fun i =>
  (squeeze (fun j => (X j).1) R (X i).1, squeeze (fun j => (X j).2) R (X i).2)

def cube (n : ℕ) (R : ℝ) : Set (Config n) :=
  Set.Icc 0 (fun _ => ((n:ℝ)*R,(n:ℝ)*R))

theorem compress_mem (X : Config n) {R : ℝ} (hr : 0 ≤ R) :
    compress X R ∈ cube n R := by
  exact ⟨fun i => ⟨(squeeze_bounds _ hr _).1,(squeeze_bounds _ hr _).1⟩,
    fun i => ⟨(squeeze_bounds _ hr _).2,(squeeze_bounds _ hr _).2⟩⟩

theorem compress_dist (X : Config n) {R : ℝ} (hr : 0 ≤ R) (i j : Fin n) :
    let a := d2 (compress X R i) (compress X R j)
    let c := d2 (X i) (X j)
    a ≤ c ∧ (a = c ∨ R^2 ≤ a) := by
  obtain ⟨h1,h2⟩ := squeeze_sq (fun k => (X k).1) hr i j
  obtain ⟨h3,h4⟩ := squeeze_sq (fun k => (X k).2) hr i j
  refine ⟨add_le_add h1 h3,?_⟩
  rcases h2 with h|h
  · rcases h4 with h'|h'
    · exact Or.inl (congrArg₂ (· + ·) h h')
    · exact Or.inr (le_add_of_nonneg_of_le (sq_nonneg _) h')
  · exact Or.inr (le_add_of_le_of_nonneg h (sq_nonneg _))

end WindowAudit
