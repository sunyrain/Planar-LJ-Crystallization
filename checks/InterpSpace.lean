import SpecContraction
import Mathlib.Analysis.Normed.Lp.lpSpace
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

namespace Interpolation

abbrev Seq₁ (ι : Type) := ↥(lp (fun _ : ι => ℝ) 1)

variable {ι κ : Type}

theorem sum_abs (x : Seq₁ ι) : HasSum (fun i => |x i|) ‖x‖ := by
  simpa only [ENNReal.toReal_one,Real.rpow_one,Real.norm_eq_abs] using
    lp.hasSum_norm (by norm_num : 0 < (1:ENNReal).toReal) x

theorem coord_le (x : Seq₁ ι) (i : ι) : |x i| ≤ ‖x‖ := by
  simpa only [Real.norm_eq_abs] using lp.norm_apply_le_norm one_ne_zero x i

def pack (f : ι → ℝ) (hf : Summable (fun i => |f i|)) : Seq₁ ι :=
  ⟨f, (memℓp_gen_iff (by norm_num : 0 < (1:ENNReal).toReal)).mpr
    (by simpa only [ENNReal.toReal_one,Real.rpow_one,Real.norm_eq_abs] using hf)⟩

theorem pack_apply (f : ι → ℝ) (hf : Summable (fun i => |f i|)) (i : ι) :
    pack f hf i = f i := rfl

def entries [Fintype ι] (f : ι → ℝ) : Seq₁ ι :=
  pack f (hasSum_fintype _).summable

theorem entries_apply [Fintype ι] (f : ι → ℝ) (i : ι) : entries f i = f i := rfl

theorem finite_norm [Fintype ι] (x : Seq₁ ι) : ‖x‖ = ∑ i, |x i| :=
  (sum_abs x).unique (hasSum_fintype _)

theorem norm_entries [Fintype ι] (f : ι → ℝ) : ‖entries f‖ = ∑ i, |f i| :=
  finite_norm _

def coord (i : ι) : Seq₁ ι →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun x => x i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun x => by rw [one_mul]; exact lp.norm_apply_le_norm one_ne_zero x i)

/-- A column bound records its summability, even on an infinite row set. -/
def Budget (f : ι → ℝ) (C : ℝ) : Prop :=
  ∃ s : ℝ, HasSum (fun i => |f i|) s ∧ s ≤ C

theorem budget_finite [Fintype ι] {f : ι → ℝ} {C : ℝ} :
    Budget f C ↔ ∑ i, |f i| ≤ C := by
  constructor
  · rintro ⟨_,h,h'⟩
    rwa [h.unique (hasSum_fintype _)] at h'
  · exact fun h => ⟨_,hasSum_fintype _,h⟩

namespace Budget
variable {f g : ι → ℝ} {A B : ℝ}

theorem summable (h : Budget f A) : Summable (fun i => |f i|) :=
  h.elim fun _ hs => hs.1.summable

def seq (h : Budget f A) := pack f h.summable

theorem apply (h : Budget f A) (i : ι) : h.seq i = f i := rfl

theorem bound (h : Budget f A) : ‖h.seq‖ ≤ A := by
  have hu : HasSum (fun i => |f i|) ‖h.seq‖ := sum_abs h.seq
  obtain ⟨s,hs,ha⟩ := h
  exact (hu.unique hs).trans_le ha

theorem mono (h : Budget f A) (hab : A ≤ B) : Budget f B := by
  obtain ⟨s,hs,ha⟩ := h
  exact ⟨s,hs,ha.trans hab⟩

theorem dominated (hg : HasSum g B) (he : ∀ i, |f i| ≤ g i) : Budget f B := by
  have hs := hg.summable.of_nonneg_of_le (fun i => abs_nonneg (f i)) he
  exact ⟨_,hs.hasSum,hasSum_le he hs.hasSum hg⟩

theorem add (h : Budget f A) (k : Budget g B) : Budget (fun i => f i + g i) (A+B) := by
  obtain ⟨_,hf,hf'⟩ := h
  obtain ⟨_,hg,hg'⟩ := k
  exact (dominated (hf.add hg) fun _ => abs_add_le _ _).mono (add_le_add hf' hg')

theorem sub (h : Budget f A) (k : Budget g B) : Budget (fun i => f i - g i) (A+B) := by
  obtain ⟨_,hf,hf'⟩ := h
  obtain ⟨_,hg,hg'⟩ := k
  exact (dominated (hf.add hg) fun _ => abs_sub _ _).mono (add_le_add hf' hg')

end Budget

def ColBound (T : κ → ι → ℝ) (C : ℝ) : Prop :=
  ∀ j, Budget (fun i => T i j) C

def act (T : κ → ι → ℝ) (x : Seq₁ ι) (i : κ) := ∑' j, x j * T i j

namespace ColBound
variable {T : κ → ι → ℝ} {C : ℝ} (h : ColBound T C)

def column (j : ι) := (h j).seq

include h in
theorem sums (x : Seq₁ ι) :
    Summable (fun j => ‖x j • h.column j‖) := by
  refine ((sum_abs x).summable.mul_right C).of_nonneg_of_le (fun _ => norm_nonneg _) ?_
  intro j
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (h j).bound (abs_nonneg _)

def run (x : Seq₁ ι) : Seq₁ κ := ∑' j, x j • h.column j

theorem trace (x : Seq₁ ι) (i : κ) :
    HasSum (fun j => x j * T i j) (h.run x i) :=
  (coord i).hasSum (h.sums x).of_norm.hasSum

theorem at_row (x : Seq₁ ι) (i : κ) : h.run x i = act T x i :=
  (h.trace x i).tsum_eq.symm

theorem norm_run (x : Seq₁ ι) : ‖h.run x‖ ≤ C*‖x‖ := by
  refine (norm_tsum_le_tsum_norm (h.sums x)).trans ?_
  rw [mul_comm C]
  apply hasSum_le _ (h.sums x).hasSum ((sum_abs x).mul_right C)
  intro j
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (h j).bound (abs_nonneg _)

theorem difference (x y : Seq₁ ι) : h.run x - h.run y = h.run (x-y) := by
  apply lp.ext
  funext i
  exact (((h.trace x i).sub (h.trace y i)).unique (by
    simp_rw [← sub_mul]
    exact h.trace (x-y) i))

theorem lip (x y : Seq₁ ι) : ‖h.run x - h.run y‖ ≤ C*‖x-y‖ := by
  rw [h.difference]
  exact h.norm_run _

theorem zero : h.run 0 = 0 := by
  apply lp.ext
  funext i
  rw [h.at_row]
  simp [act]

end ColBound

end Interpolation

end PlanarLJ.Spectral
