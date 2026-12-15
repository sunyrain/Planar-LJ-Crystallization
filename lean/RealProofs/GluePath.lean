import GlueSweep
open PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction
noncomputable section
namespace PlanarLJ.RealCheck


theorem tangent_step {B : Bulk ℝ} (hb : B.correct) {ν : Pt} (hu : unit ν) :
    ∃ e : Pt, Lattice B.b e ∧ unit e ∧ 1/2 ≤ cross ν e := by
  have choose (e : Pt) (hl : Lattice B.b e) (he : unit e)
      (ht : cross ν e ≤ -1/2 ∨ 1/2 ≤ cross ν e) :
      ∃ v : Pt, Lattice B.b v ∧ unit v ∧ 1/2 ≤ cross ν v := by
    rcases ht with h|h
    · refine ⟨(-1:ℤ) • e,lattice_zsmul hl _,?_,?_⟩
      · simpa [unit,norm2,dot] using he
      · simp [cross] at *
        linarith
    exact ⟨e,hl,he,h⟩
  by_cases h : ν.2 ≤ -1/2 ∨ 1/2 ≤ ν.2
  · apply choose (1,0)
    · exact ⟨1,0,by simp [latticePoint,intR_real]⟩
    · norm_num [unit,norm2,dot]
    simp only [cross]
    rcases h with h|h
    · right; linarith
    left; linarith
  push Not at h
  apply choose (1/2,B.b)
  · exact ⟨0,1,by simp [latticePoint,intR_real]⟩
  · unfold unit norm2 dot
    linarith [hb.2.1]
  have hn : 3/4 ≤ ν.1^2 := by
    unfold unit norm2 dot at hu
    nlinarith [mul_nonneg (sub_nonneg.mpr h.1.le) (sub_nonneg.mpr h.2.le)]
  have hsq : (3/4)^2 ≤ (ν.1*B.b)^2 := by
    rw [mul_pow]
    nlinarith [show B.b^2 = 3/4 by nlinarith [hb.2.1]]
  simp only [cross]
  by_contra! ht
  nlinarith [mul_pos (show 0 < ν.1*B.b+3/4 by linarith)
    (show 0 < 3/4-ν.1*B.b by linarith)]

theorem central_near {N : ℕ} {A s : ℝ} (ha : 0 < A)
    (hl : -(((N:ℝ)-1)*A) ≤ s) (hr : s ≤ ((N:ℝ)-1)*A) :
    ∃ i : CopyId, central N i ∧ i.2 = false ∧
      -A/2 ≤ s-i.1*A ∧ s-i.1*A ≤ A/2 := by
  obtain ⟨j,hj,hj'⟩ := near_integer (s/A)
  have h1 := mul_le_mul_of_nonneg_right hj ha.le
  have h2 := mul_le_mul_of_nonneg_right hj' ha.le
  have he := div_mul_cancel₀ s ha.ne'
  have h3 : -(N:ℝ) < j := by
    apply lt_of_mul_lt_mul_right _ ha.le
    linarith
  have h4 : (j:ℝ) < N := by
    apply lt_of_mul_lt_mul_right _ ha.le
    linarith
  exact ⟨(j,false),⟨by exact_mod_cast h3,by exact_mod_cast h4⟩,rfl,
    by simpa only using (show -A/2 ≤ s-j*A by linarith),
    by simpa only using (show s-j*A ≤ A/2 by linarith)⟩

theorem bottom_in {B : Bulk ℝ} {ν a d z : Pt} {l m : ℝ} {X : Config ℝ}
    {N : ℕ} {i : CopyId} (hi : central N i)
    (hg : GlueSize l m) (hs : Stride B ν l a d)
    (hc : admissibleCell B Real.sqrt ν l X) (hz : Lattice B.b z)
    (hn : -l/2-12 ≤ dot z ν ∧ dot z ν ≤ -l/2+12)
    (ht : -l/2-12 ≤ cross ν z ∧ cross ν z ≤ l/2+12) :
    place a d i z ∈ copies a d X N := by
  have h₀ := hg.mlo
  have hl := hg.large
  by_cases h : dot z ν ≤ -l/2+3 ∨ ¬ inInterval l (cross ν z)
  · exact reference_covered hi hg hs hc hz (by constructor <;> linarith)
      (by constructor <;> linarith) h
  push Not at h
  apply copy_in (mem_stripIds.mpr ⟨hi.1.le,hi.2.le⟩)
  apply collar_in hc hz
  · constructor <;> linarith
  · constructor <;> linarith [h.2.1,h.2.2]
  left
  linarith only [hg.collar,h₀,hn]

def stepSite (z e : Pt) (j : ℕ) : Pt := z+((j:ℤ)-10) • e

theorem step_metric {e : Pt} (he : unit e) (z : Pt) (j : ℕ) :
    d2 (stepSite z e j) (stepSite z e (j+1)) = 1 := by
  calc
    _ = norm2 e := by simp [stepSite,d2,csub,norm2,dot]; ring
    _ = _ := he

theorem step_cross (ν z e : Pt) (j : ℕ) :
    cross ν (stepSite z e j) = cross ν z + ((j:ℝ)-10)*cross ν e := by
  simp [stepSite,cross]
  ring

theorem step_close {ν e : Pt} (hu : unit ν) (he : unit e) (z : Pt) {j : ℕ} (hj : j ≤ 20) :
    (-10 ≤ dot z ν-dot (stepSite z e j) ν ∧ dot z ν-dot (stepSite z e j) ν ≤ 10) ∧
    (-10 ≤ cross ν z-cross ν (stepSite z e j) ∧ cross ν z-cross ν (stepSite z e j) ≤ 10) := by
  have hd : d2 z (stepSite z e j) = ((j:ℝ)-10)^2 * norm2 e := by
    simp [stepSite,d2,csub,norm2,dot]
    ring
  apply projections (frame hu) (by norm_num)
  rw [hd,show norm2 e = 1 from he]
  have hj' : (j:ℝ) ≤ 20 := by exact_mod_cast hj
  nlinarith [(show 0 ≤ (j:ℝ) by positivity)]

end PlanarLJ.RealCheck
