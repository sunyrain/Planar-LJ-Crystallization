import CapDiskCut
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Count
open Push


variable {B : Bulk ℝ} {F : ℕ → ℝ} {X Y Z : Config ℝ} {R : ℝ}

def diskC (B : Bulk ℝ) := 12 * upperC B + 5760000

theorem diskC_pos (hb : B.correct) : 0 < diskC B := by
  unfold diskC
  linarith only [positiveUpper hb]

theorem subset_cost (hb : B.correct) (hm : ∀ n, minimum B n (F n))
    (hp : X.Perm (Y ++ Z)) (hz : Z.Nodup) :
    delta B Y ≤ upperC B * √(Y.length : ℝ) - coupling B Y Z +
      (energy B X - F X.length) := by
  have he : X.length = Z.length + Y.length := by
    rw [hp.length_eq,List.length_append,Nat.add_comm]
  have ha := additionExcess realField hb hm Z.length Y.length
  simp only [natR_real,Nat.cast_add] at ha
  rw [delta,natR_real,he,energyPerm B hp,appendEnergy]
  linarith only [ha,(hm Z.length).2 Z ⟨hz,rfl⟩]

/-- A slightly enlarged ball has a controlled cross interaction.
The energy gap enters additively with coefficient one. -/
theorem disk_subset_sep (hb : B.correct) (hm : ∀ n, minimum B n (F n))
    (hs : PlanarLJ.Analysis.Sep (1/2) X) (x : Pt) (hr : 0 ≤ R) :
    ∃ Y : Config ℝ, Y.Nodup ∧ (∀ p ∈ Y, p ∈ X) ∧
      (∀ p ∈ X, d2 p x ≤ R^2 → p ∈ Y) ∧
      delta B Y ≤ diskC B * (1+R) + (energy B X - F X.length) := by
  let m := ⌊R⌋₊+1
  have h₁ : R < (m:ℝ) := by simpa only [m,Nat.cast_add,Nat.cast_one] using Nat.lt_floor_add_one R
  have h₂ : (m:ℝ) ≤ 1+R := by
    unfold m
    push_cast
    linarith only [Nat.floor_le hr]
  obtain ⟨Y,Z,hp,hy,hk,hi⟩ := Disk.cut hb hs (m := m) (by unfold m; omega) x
  obtain ⟨hY,hZ,hy',_⟩ := sepPart hs hp
  refine ⟨Y,hY.1,hy',?_,?_⟩
  · intro p h hx
    apply hy p h
    apply le_trans _ h₁.le
    rw [len,distSymm]
    exact Real.sqrt_le_iff.mpr ⟨hr,hx⟩
  apply (subset_cost hb hm hp hZ.1).trans
  refine add_le_add ?_ le_rfl
  apply le_trans _ (mul_le_mul_of_nonneg_left h₂ (diskC_pos hb).le)
  unfold diskC
  linarith only [hi,mul_le_mul_of_nonneg_left hk (positiveUpper hb).le]

theorem disk_subset (hb : B.correct) (hm : ∀ n, minimum B n (F n))
    (hn : X.Nodup) (hw : Wide X) (x : Pt) (hr : 0 ≤ R) :
    ∃ Y : Config ℝ, Y.Nodup ∧ (∀ p ∈ Y, p ∈ X) ∧
      (∀ p ∈ X, d2 p x ≤ R^2 → p ∈ Y) ∧
      delta B Y ≤ diskC B * (1+R+(energy B X - F X.length)) := by
  have hs : PlanarLJ.Analysis.Sep (1/2) X :=
    ⟨hn,fun p hp q hq he => by linarith only [hw p hp q hq he]⟩
  obtain ⟨Y,hy,hy',hc,hd⟩ := disk_subset_sep hb hm hs x hr
  refine ⟨Y,hy,hy',hc,hd.trans ?_⟩
  rw [mul_add (diskC B) (1+R)]
  exact add_le_add le_rfl (le_mul_of_one_le_left
    (sub_nonneg.mpr ((hm _).2 X ⟨hn,rfl⟩)) (by
      unfold diskC
      linarith only [positiveUpper hb]))

end PlanarLJ.Cap.Count
