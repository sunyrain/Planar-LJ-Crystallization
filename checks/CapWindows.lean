import CapLocal
import CapMosaic
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap

variable {B : Bulk ℝ} {c : Pt → ℝ} {Y : ℕ → Layer}

/-- A local surface test. r is the inner side in macroscopic units.
The direction is in the local crystal frame. -/
structure Window where
  mask : Cut
  ν : Pt
  normal : unit ν
  r : ℝ
  pos : 0 < r
  slack : ℝ
  nonneg : 0 ≤ slack

def Window.weight (w : Window) (x : Pt) := 1 - (1-w.mask.f x)^2

/-- The window may have a nonzero fitting error. It is essential that
the actual replacement cell contains at least the inner side length. -/
def Fits (B : Bulk ℝ) (Y : ℕ → Layer) (w : Window) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ j in atTop, ∃ p : Patch B w.ν,
    w.r ≤ (Y j).ε*p.l ∧
    (Y j).ε*p.q ≤ (Y j).testEnergy B w.weight + w.slack + δ

theorem patch_floor {ν : Pt} (hu : tension B Real.sqrt ν (c ν)) {d : ℝ} (hd : 0 < d) :
    ∃ L, 0 < L ∧ ∀ p : Patch B ν, L ≤ p.l → p.l*(c ν - d) ≤ p.q := by
  obtain ⟨f,⟨l₀,h₀,hf⟩,ha,_⟩ := hu
  obtain ⟨l₁,h₁⟩ := ha d hd
  refine ⟨max l₀ l₁,h₀.trans_le (le_max_left _ _),?_⟩
  intro p hl
  have hq := (hf p.l (max_le_iff.mp hl).1).2.1 _ ⟨p.X,p.valid,p.value⟩
  rw [mul_comm]
  exact ((le_div_iff₀ p.pos).mp (h₁ _ (max_le_iff.mp hl).2)).trans hq

theorem window_floor (hb : B.correct) (K : Comparison B Real.sqrt)
    (hc : CellLaw B Real.sqrt c) (hε : Tendsto (fun j => (Y j).ε) atTop (𝓝 0))
    {w : Window} (h : Fits B Y w) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ j in atTop, w.r * c w.ν - w.slack ≤ (Y j).testEnergy B w.weight + δ := by
  have hu := hc _ w.normal
  have hpos : 0 < c w.ν := by linarith only [cell_tension_floor K hb w.normal hu]
  let d := min (c w.ν) (δ/2/w.r)
  have hsmall : w.r*d ≤ δ/2 := by
    rw [mul_comm]
    exact (le_div_iff₀ w.pos).mp (min_le_right _ _)
  have hd' : 0 < d := lt_min hpos (div_pos (by positivity) w.pos)
  obtain ⟨L,hL,hp⟩ := patch_floor hu hd'
  filter_upwards [h (δ/2) (by positivity),
    hε.eventually (gt_mem_nhds (div_pos w.pos hL))] with j hj hj'
  obtain ⟨p,hl,hq⟩ := hj
  have hl' : L ≤ p.l := by
    apply le_of_mul_le_mul_left _ (Y j).pos
    exact ((lt_div_iff₀ hL).mp hj').le.trans hl
  have h₁ := mul_le_mul_of_nonneg_left (hp p hl') (Y j).pos.le
  have h₂ := mul_le_mul_of_nonneg_right hl
    (sub_nonneg.mpr (show d ≤ c w.ν from min_le_left _ _))
  linarith only [h₁,h₂,hq,hsmall]

/-- Pointwise disjointness suffices. The supports may meet where both
masks vanish. -/
def Apart {n : ℕ} (w : Fin n → Window) : Prop :=
  ∀ x i k, i ≠ k → (w i).mask.f x ≠ 0 → (w k).mask.f x = 0

variable {n : ℕ} {w : Fin n → Window}

private theorem one_at_time (ha : Apart w) (x : Pt) :
    (∑ i, (w i).mask.f x) ∈ Set.Icc (0:ℝ) 1 ∧
      1 - (1-∑ i, (w i).mask.f x)^2 = ∑ i, (w i).weight x := by
  by_cases h : ∀ i, (w i).mask.f x = 0
  · simp [Window.weight,h]
  push_neg at h
  obtain ⟨i,hi⟩ := h
  have he : ∑ k, (w k).mask.f x = (w i).mask.f x := by
    apply Finset.sum_eq_single i
    · exact fun k _ hk => ha x i k hk.symm hi
    · simp
  rw [he]
  refine ⟨(w i).mask.range x,?_⟩
  symm
  apply Finset.sum_eq_single i
  · intro k _ hk
    simp [Window.weight,ha x i k hk.symm hi]
  · simp

def outside (ha : Apart w) : Cut where
  f x := 1 - ∑ i, (w i).mask.f x
  L := ∑ i, (w i).mask.L
  nonneg := Finset.sum_nonneg (fun i _ => (w i).mask.nonneg)
  range := by
    intro x
    have h := (one_at_time ha x).1
    exact ⟨sub_nonneg.mpr h.2,sub_le_self _ h.1⟩
  lip := by
    intro x y
    rw [sub_sub_sub_cancel_left,← Finset.sum_sub_distrib,Finset.sum_mul]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro i _
    rw [abs_sub_comm]
    exact (w i).mask.lip x y

private theorem commute (X : Config ℝ) (g : Fin n → Pt → ℝ) :
    vsum X (fun x => ∑ i, g i x) = ∑ i, vsum X (g i) := by
  induction X with
  | nil => simp [vsum]
  | cons x X ih =>
    simp only [vsum,List.foldr_cons] at ih ⊢
    rw [ih,Finset.sum_add_distrib]

theorem split_windows (J : KernelData B) (Z : Layer) (ha : Apart w) :
    (∑ i, Z.testEnergy B (w i).weight) + Z.rest J (outside ha) + Z.row J (outside ha) =
      Z.ε * delta B Z.X := by
  rw [← Z.split_energy J (outside ha)]
  congr 2
  unfold Layer.testEnergy
  rw [← Finset.mul_sum]
  congr 1
  rw [← commute]
  apply vsumCongr
  intro x _
  dsimp only [outside]
  rw [(one_at_time ha (Z.point x)).2,Finset.sum_mul]

end PlanarLJ.Cap
