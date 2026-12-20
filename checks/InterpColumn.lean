import InterpMatrix
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

namespace Interpolation

/-- A column can be tested on arbitrary finite sets of rows. This
lets us commute a finite sum with each integral before passing to ℓ¹. -/
def Column {ι E : Type} [SeminormedAddCommGroup E] (f : ι → E) (C : ℝ) : Prop :=
  ∀ u : Finset ι, ∑ i ∈ u, ‖f i‖ ≤ C

namespace Column
variable {ι κ E : Type} [SeminormedAddCommGroup E] {f : ι → E} {C D : ℝ}

theorem mono (h : Column f C) (hl : C ≤ D) : Column f D := fun u => (h u).trans hl

theorem nonneg (h : Column f C) : 0 ≤ C := by simpa using h ∅

theorem real {g : ι → ℝ} (h : Column g C) : Budget g C := by
  simp only [Column,Real.norm_eq_abs] at h
  have hs := summable_of_sum_le (fun i => abs_nonneg (g i)) h
  exact ⟨_,hs.hasSum,hs.tsum_le_of_sum_le h⟩

theorem re {g : ι → ℂ} (h : Column g C) : Budget (fun i => (g i).re) C := by
  apply real
  intro u
  simp only [Real.norm_eq_abs]
  exact (Finset.sum_le_sum fun i _ => Complex.abs_re_le_norm (g i)).trans (h u)

theorem scale {g : ι → ℂ} (h : Column g C) (z : ℂ) :
    Column (fun i => z * g i) (‖z‖ * C) := by
  intro u
  simp only [norm_mul,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (h u) (norm_nonneg _)

theorem total [Fintype κ] {g : κ → ι → E} {c : κ → ℝ} (h : ∀ j, Column (g j) (c j)) :
    Column (fun i => ∑ j, g j i) (∑ j, c j) := by
  intro u
  apply (Finset.sum_le_sum (fun i _ => norm_sum_le _ _)).trans
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun j _ => h j u

theorem pair {g : ι × Bool → E}
    (h : ∀ u : Finset ι, ∑ i ∈ u, (‖g (i,false)‖+‖g (i,true)‖) ≤ C) :
    Column g C := by
  classical
  intro u
  have he : u ⊆ (u.image Prod.fst) ×ˢ (Finset.univ : Finset Bool) :=
    fun i hi => Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hi,Finset.mem_univ _⟩
  apply (Finset.sum_le_sum_of_subset_of_nonneg he fun _ _ _ => norm_nonneg _).trans
  rw [Finset.sum_product]
  simp_rw [Fintype.sum_bool,add_comm ‖g (_,true)‖]
  exact h _

end Column

theorem Budget.scale {ι : Type} {f : ι → ℝ} {C : ℝ} (h : Budget f C) (a : ℝ) :
    Budget (fun i => a*f i) (|a| * C) := by
  obtain ⟨s,hs,he⟩ := h
  simp only [Budget,abs_mul]
  exact ⟨_,hs.mul_left _,mul_le_mul_of_nonneg_left he (abs_nonneg _)⟩

theorem Budget.zero {ι : Type} {C : ℝ} (hc : 0 ≤ C) : Budget (fun _ : ι => 0) C := by
  apply Column.real
  simpa [Column] using hc

/-- Sum a geometric bound one complete residue block at a time.
The first block starts at the tail cutoff, not at a multiple of 36. -/
theorem period_sum {f : ℕ → ℝ} {C r : ℝ} (hf : ∀ n, 0 ≤ f n)
    (hr : 0 ≤ r) (hr' : r < 1)
    (h : ∀ k : ℕ, ∑ j : Fin 36, f (k*36+j) ≤ C*r^k) (u : Finset ℕ) :
    ∑ i ∈ u, f i ≤ C/(1-r) := by
  let e := Nat.divModEquiv 36
  let w := u.image (fun n => (e n).1)
  have hh : u.image e ⊆ w ×ˢ Finset.univ := by
    rw [Finset.image_subset_iff]
    exact fun n hn => Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hn,Finset.mem_univ _⟩
  have hc : 0 ≤ C := by
    simpa using le_trans (Finset.sum_nonneg fun _ _ => hf _) (h 0)
  have hs := (hasSum_geometric_of_lt_one hr hr').mul_left C
  calc
    _ = ∑ i ∈ u.image e, f (e.symm i) := by rw [Finset.sum_image e.injective.injOn]; simp
    _ ≤ ∑ i ∈ w ×ˢ Finset.univ, f (e.symm i) :=
      Finset.sum_le_sum_of_subset_of_nonneg hh fun _ _ _ => hf _
    _ ≤ ∑ k ∈ w, C*r^k := by
      rw [Finset.sum_product]
      exact Finset.sum_le_sum fun k _ => h k
    _ ≤ _ := by
      rw [div_eq_mul_inv,← hs.tsum_eq]
      exact hs.summable.sum_le_tsum _ fun i _ => mul_nonneg hc (pow_nonneg hr _)

structure Rows (ι : Type) where
  node : ι → ℤ
  onGrid : ι → Prop
  dec : ∀ i, Decidable (onGrid i)
  weight : ℝ

def finiteRows : Rows (Fin 10) := ⟨early,fun _ => True,fun _ => isTrue trivial,0.54⟩
def tailRows : Rows ℕ := ⟨late,Active,fun _ => inferInstance,0.34⟩

def Rows.read {ι E : Type} [Zero E] (R : Rows ι) (g : ℤ → Bool → E) (i : ι × Bool) : E :=
  @ite E (R.onGrid i.1) (R.dec _) (g (R.node i.1) i.2) 0

end Interpolation

end PlanarLJ.Spectral
