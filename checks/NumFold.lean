import NumExp
import InterpMatrix
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

namespace Interpolation

variable {ι : Type}

def foldR (l : List ι) (f : ι → BallR) :=
  l.foldr (fun i r => (f i).add r) (BallR.constant 0)

def foldC (l : List ι) (f : ι → BallC) :=
  l.foldr (fun i r => (f i).add r) BallC.zero

def prodR (l : List ι) (f : ι → BallR) :=
  l.foldr (fun i r => (f i).mul r) (BallR.constant 1)

theorem foldR_sum [DecidableEq ι] {l : List ι} (hl : l.Nodup) (f : ι → BallR) (g : ι → ℝ)
    (h : ∀ i ∈ l.toFinset, (f i).Holds (g i)) :
    (foldR l f).Holds (∑ i ∈ l.toFinset, g i) := by
  induction l with
  | nil => rw [List.toFinset_nil,Finset.sum_empty]; exact BallR.zero
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    rw [List.toFinset_cons,Finset.sum_insert (by simpa using hi)]
    rw [List.toFinset_cons] at h
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih hl fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem foldC_sum [DecidableEq ι] {l : List ι} (hl : l.Nodup) (f : ι → BallC) (g : ι → ℂ)
    (h : ∀ i ∈ l.toFinset, (f i).Holds (g i)) :
    (foldC l f).Holds (∑ i ∈ l.toFinset, g i) := by
  induction l with
  | nil => rw [List.toFinset_nil,Finset.sum_empty]; exact BallC.has_zero
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    rw [List.toFinset_cons,Finset.sum_insert (by simpa using hi)]
    rw [List.toFinset_cons] at h
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih hl fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem prodR_prod [DecidableEq ι] {l : List ι} (hl : l.Nodup) (f : ι → BallR) (g : ι → ℝ)
    (h : ∀ i ∈ l.toFinset, (f i).Holds (g i)) :
    (prodR l f).Holds (∏ i ∈ l.toFinset, g i) := by
  induction l with
  | nil => rw [List.toFinset_nil,Finset.prod_empty]; exact BallR.one
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    rw [List.toFinset_cons,Finset.prod_insert (by simpa using hi)]
    rw [List.toFinset_cons] at h
    exact (h i (Finset.mem_insert_self _ _)).mul
      (ih hl fun j hj => h j (Finset.mem_insert_of_mem hj))

def indices : List ℤ := [0,1,3,4,7,9,12,13,16,19,21,25,27,28,31]
def freqs : List ℤ := (List.range 31).map (fun j => (j:ℤ)-15)
def slots : List Slot := (List.finRange 10).flatMap fun i => [(i,false),(i,true)]

theorem indices_set : indices.toFinset = residues := by decide +kernel
theorem indices_ok : indices.Nodup := by decide +kernel
theorem freqs_set : freqs.toFinset = modes := by decide +kernel
theorem freqs_ok : freqs.Nodup := by decide +kernel
theorem slots_set : slots.toFinset = Finset.univ := by decide +kernel
theorem slots_ok : slots.Nodup := by decide +kernel

theorem slots_mem (i : Slot) : i ∈ slots := by
  rw [← List.mem_toFinset,slots_set]; exact Finset.mem_univ _

theorem indices_erase {a : ℤ} (ha : a ∈ residues) :
    (indices.erase a).toFinset = residues.erase a :=
  (by decide +kernel : ∀ i ∈ indices, (indices.erase i).toFinset = residues.erase i) a
    (List.mem_toFinset.mp (indices_set.symm ▸ ha))

theorem sum_slots (f : Slot → BallR) (g : Slot → ℝ) (h : ∀ i, (f i).Holds (g i)) :
    (foldR slots f).Holds (∑ i, g i) := by
  rw [← slots_set]
  exact foldR_sum slots_ok f g fun i _ => h i

theorem sum_modes (f : ℤ → BallC) (g : ℤ → ℂ)
    (h : ∀ i ∈ modes, (f i).Holds (g i)) :
    (foldC freqs f).Holds (∑ i : Mode, g i) := by
  rw [Finset.sum_coe_sort,← freqs_set]
  exact foldC_sum freqs_ok f g (by rwa [freqs_set])

def πB : BallR := ⟨314159265358979323846 * 10^30,10^30⟩
def βB : BallR := ⟨86602540378443864676372317075293618347140262690519,1⟩
def τB := BallR.frac 54 100
def σB := BallR.frac 34 100
def κB := πB.divNat 36

theorem pi_ok : πB.Holds Real.pi := by
  norm_num [πB,BallR.Holds,BallR.scale,abs_le]
  constructor <;> linarith [Real.pi_gt_d20,Real.pi_lt_d20]

theorem beta_ok {B : Bulk ℝ} (hb : B.correct) : βB.Holds B.b := by
  have hp := hb.1
  have he := hb.2.1
  norm_num [βB,BallR.Holds,BallR.scale,abs_le]
  constructor
  · by_contra! h
    nlinarith [mul_pos (show (0:ℝ) < 86602540378443864676372317075293618347140262690518 -
      B.b*10^50 by linarith) (show 0 < 86602540378443864676372317075293618347140262690518 +
        B.b*10^50 by positivity)]
  by_contra! h
  nlinarith [mul_pos (show 0 < B.b*10^50 - 86602540378443864676372317075293618347140262690520
    by linarith) (show 0 < 86602540378443864676372317075293618347140262690520 + B.b*10^50
      by positivity)]

theorem tau_ok : τB.Holds 0.54 := by
  norm_num [τB,BallR.frac,BallR.Holds,BallR.scale]

theorem sigma_ok : σB.Holds 0.34 := by
  norm_num [σB,BallR.frac,BallR.Holds,BallR.scale]

theorem kappa_ok : κB.Holds (Real.pi/36) := by
  simpa only [Nat.cast_ofNat] using pi_ok.divNat (by decide : 0 < 36)

end Interpolation

end PlanarLJ.Spectral
