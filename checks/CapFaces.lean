import CapTransfer
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap

open Classical
variable {B : Bulk ℝ} {X : Config ℝ} {N : ℕ} {p : Pt}

/-- The geometric input can consist solely of the good faces. No bound
on the number of missing triangles at individual sites is needed. -/
structure Faces (X : Config ℝ) (N : ℕ) (p : Pt) where
  n : ℕ
  A : Fin n → Set Pt
  c : Fin n → Finset Pt
  mesh : ℝ
  measurable : ∀ i, MeasurableSet (A i)
  finite : ∀ i, volume (A i) ≠ ⊤
  vertices : ∀ i, (c i).card = 3 ∧ c i ⊆ X.toFinset
  degree : ∀ x ∈ X, (Finset.univ.filter (fun i => x ∈ c i)).card ≤ 6
  near : ∀ i, ∀ x ∈ c i, ∀ y ∈ A i, dist y (relocate Real.sqrt N p x) ≤ mesh
  cover : ∀ᵐ y ∂volume, label Real.sqrt N p X y ≠ origin → ∃ i, y ∈ A i

namespace Faces

variable (F : Faces X N p) (B : Bulk ℝ)

def loss := ∑ i, max 0 (volume.real (F.A i) - B.b/N/2)

def share (i : Fin F.n) :=
  if volume.real (F.A i) ≤ B.b/N/2 then (1:ℝ) else (B.b/N/2) / volume.real (F.A i)

private theorem share_bounds (hb : B.correct) (i : Fin F.n) :
    F.share B i ∈ Set.Icc (0:ℝ) 1 ∧ volume.real (F.A i) * F.share B i ≤ B.b/N/2 ∧
    volume.real (F.A i) * (1 - F.share B i) = max 0 (volume.real (F.A i) - B.b/N/2) := by
  have h0 : 0 ≤ B.b/N/2 := by have := hb.1; positivity
  unfold share
  split
  · rename_i h
    simp [h]
  · rename_i h
    have hl := lt_of_not_ge h
    have hp := h0.trans_lt hl
    rw [mul_sub,mul_one,mul_div_cancel₀ _ hp.ne',max_eq_right (sub_nonneg.mpr hl.le)]
    exact ⟨⟨div_nonneg h0 hp.le,(div_le_one hp).mpr hl.le⟩,le_rfl,rfl⟩

def part (i : Fin F.n) (z : ℝ) := (F.A i).indicator (fun _ => z)

private theorem part_int (i : Fin F.n) (z : ℝ) : Integrable (F.part i z) volume :=
  (integrable_indicator_iff (F.measurable i)).mpr (integrableOn_const (F.finite i))

private theorem part_value (i : Fin F.n) (z : ℝ) :
    ∫ y, F.part i z y = volume.real (F.A i) * z := by
  rw [part,integral_indicator_const _ (F.measurable i),smul_eq_mul]

def pieces (x : Pt) := Finset.univ.filter (fun i => x ∈ F.c i)

def tile (x y : Pt) := ∑ i ∈ F.pieces x, F.part i (F.share B i/3) y

def bad (y : Pt) := ∑ i, F.part i (1-F.share B i) y

private theorem pos_part {i : Fin F.n} {z : ℝ} (hz : 0 ≤ z) (y : Pt) :
    0 ≤ F.part i z y := by
  by_cases h : y ∈ F.A i <;> simp [part,h,hz]

private theorem cap (hb : B.correct) (x : Pt) (hx : x ∈ X) :
    (∫ y, F.tile B x y) ≤ B.b/N := by
  unfold tile
  rw [integral_finset_sum _ (fun i _ => F.part_int i _)]
  have ht : (F.pieces x).card ≤ 6 := F.degree _ hx
  have h6 : ((F.pieces x).card:ℝ) ≤ 6 := by exact_mod_cast ht
  have h₀ := hb.1
  calc
    _ ≤ ∑ _i ∈ F.pieces x, B.b/N/6 := by
      apply Finset.sum_le_sum
      intro i _
      rw [F.part_value]
      linarith only [(F.share_bounds B hb i).2.1]
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      linarith only [mul_le_mul_of_nonneg_right h6 (show 0 ≤ B.b/N by positivity)]

theorem lost_area (hb : B.correct) : (∫ y, F.bad B y) = F.loss B := by
  unfold bad loss
  rw [integral_finset_sum _ (fun i _ => F.part_int i _)]
  exact Finset.sum_congr rfl (fun i _ =>
    (F.part_value i _).trans (F.share_bounds B hb i).2.2)

variable {B}
def tiles (hb : B.correct) : Tiles B N p X where
  t := F.tile B
  bad := F.bad B
  r := F.mesh
  finite x _ := integrable_finset_sum _ (fun i _ => F.part_int i _)
  positive x _ y := Finset.sum_nonneg fun i _ =>
    F.pos_part (div_nonneg (F.share_bounds B hb i).1.1 (by norm_num)) y
  capacity := F.cap B hb
  near := by
    intro x _ y hy
    by_contra hn
    apply hy
    apply Finset.sum_eq_zero
    intro i hi
    have h : y ∉ F.A i := fun h' => hn (F.near i x (Finset.mem_filter.mp hi).2 y h')
    simp [part,h]
  integrable := integrable_finset_sum _ (fun i _ => F.part_int i _)
  nonneg y := Finset.sum_nonneg fun i _ =>
    F.pos_part (sub_nonneg.mpr (F.share_bounds B hb i).1.2) y
  cover := by
    filter_upwards [F.cover] with y hy
    intro h
    obtain ⟨i,hi⟩ := hy h
    have hp (k : Fin F.n) := F.pos_part (i := k)
      (div_nonneg (F.share_bounds B hb k).1.1 (by norm_num : (0:ℝ) ≤ 3)) y
    have hpart : F.share B i ≤ ∑ x ∈ X.toFinset, F.tile B x y := by
      calc
        _ = ∑ _x ∈ F.c i, F.share B i/3 := by
          rw [Finset.sum_const,(F.vertices i).1,nsmul_eq_mul]
          push_cast
          ring
        _ ≤ ∑ x ∈ F.c i, F.tile B x y := by
          apply Finset.sum_le_sum
          intro x hx
          have hm : i ∈ F.pieces x := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩
          exact le_trans (by simp [part,hi] : F.share B i/3 ≤ F.part i (F.share B i/3) y)
            (Finset.single_le_sum (f := fun k => F.part k (F.share B k/3) y) (fun k _ => hp k) hm)
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (F.vertices i).2
          (fun x _ _ => Finset.sum_nonneg (fun k _ => hp k))
    have hbad : 1 - F.share B i ≤ F.bad B y := by
      have hm := Finset.single_le_sum (f := fun k => F.part k (1-F.share B k) y)
        (fun k _ => F.pos_part (sub_nonneg.mpr (F.share_bounds B hb k).1.2) y)
        (Finset.mem_univ i)
      exact le_trans (by simp [part,hi]) hm
    linarith only [hpart,hbad]

end Faces

structure FaceCover (B : Bulk ℝ) (X : ℕ → Config ℝ) (h : ℕ → ℕ) (p : ℕ → Pt) where
  faces : ∀ j, Faces (X (h j)) (h j) (p j)
  mesh : Tendsto (fun j => (faces j).mesh) atTop (𝓝 0)
  loss : Tendsto (fun j => (faces j).loss B) atTop (𝓝 0)

def FaceCover.toCover {X : ℕ → Config ℝ} {h : ℕ → ℕ} {p : ℕ → Pt}
    (hb : B.correct) (H : FaceCover B X h p) : Cover B X h p where
  a j := (H.faces j).tiles hb
  mesh := H.mesh
  missing := H.loss.congr (fun j => ((H.faces j).lost_area B hb).symm)

end PlanarLJ.Cap
