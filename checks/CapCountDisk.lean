import CapCountGlobal
import CapCountRaw
import CapDisk
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Count
open Classical Push

variable {B : Bulk ℝ} {J : KernelData B} {F : ℕ → ℝ} {X : Config ℝ} {R ρ : ℝ} {N : ℕ}

def countC (B : Bulk ℝ) := wideC * (3 * diskC B)

theorem countC_pos (hb : B.correct) : 0 < countC B := mul_pos wideC_pos (mul_pos (by norm_num) (diskC_pos hb))

/-- Enlarging the cut by two preserves the full list of short triangles
at every site of the requested disc. No triangulation is used at the
weaker separation threshold. -/
theorem disk_count_sep (hb : B.correct) (hj : Margin J) (hm : ∀ n, minimum B n (F n))
    (hs : PlanarLJ.Analysis.Sep (1/2) X) (x : Pt) (hr : 0 ≤ R) :
    (((bad X).filter fun t => d2 t x ≤ R^2).card : ℝ) ≤
      countC B * (1+R+(energy B X-F X.length)) := by
  obtain ⟨Y,hy,hsub,hcover,hd⟩ :=
    disk_subset_sep hb hm hs x (show 0 ≤ R+2 by positivity)
  have ht : PlanarLJ.Analysis.Sep (1/2) Y :=
    ⟨hy,fun a ha b hh => hs.2 a (hsub a ha) b (hsub b hh)⟩
  have hc : (bad X).filter (fun t => d2 t x ≤ R^2) ⊆ bad Y := by
    intro t ht'
    obtain ⟨ht',hd'⟩ := Finset.mem_filter.mp ht'
    refine Star.local_bad ?_ (fun y hy _ => hsub y hy) ht'
    intro y hh hty
    apply hcover y hh
    have htx : len t x ≤ R := Real.sqrt_le_iff.mpr ⟨hr,hd'⟩
    have hxy : len y x ≤ R + 2 := by
      rw [len_symm t y] at hty
      linarith only [len_triangle y t x,htx,hty]
    exact (Real.sqrt_le_iff.mp hxy).2
  rw [countC,mul_assoc]
  apply le_trans (Nat.cast_le.mpr (Finset.card_le_card hc))
  apply (sep_count hb hj ht).trans
  apply mul_le_mul_of_nonneg_left _ wideC_pos.le
  have hg := sub_nonneg.mpr ((hm _).2 X ⟨hs.1,rfl⟩)
  have he := le_mul_of_one_le_left hg (show 1 ≤ 3 * diskC B by
    unfold diskC
    linarith only [positiveUpper hb])
  linarith only [hd,he,mul_nonneg (diskC_pos hb).le hr]

theorem disk_count (hb : B.correct) (hj : Margin J) (hm : ∀ n, minimum B n (F n))
    (hn : X.Nodup) (hw : Wide X) (x : Pt) (hr : 0 ≤ R) :
    (((bad X).filter fun t => d2 t x ≤ R^2).card : ℝ) ≤
      countC B * (1+R+(energy B X-F X.length)) :=
  disk_count_sep hb hj hm (wide_sep hn hw) x hr

theorem relocate_disk (hn : 0 < √(N:ℝ)) (p x t : Pt)
    (h : d2 (relocate Real.sqrt N p t) x ≤ ρ^2) :
    d2 t (scale (√(N:ℝ)) (p+x)) ≤ (√(N:ℝ)*ρ)^2 := by
  have he : d2 t (scale (√(N:ℝ)) (p+x)) =
      (√(N:ℝ))^2 * d2 (relocate Real.sqrt N p t) x := by
    simp only [d2,norm2,dot,csub,scale,relocate,natR_real,Prod.fst_add,Prod.snd_add]
    field_simp
    ring
  rw [he,mul_pow]
  exact mul_le_mul_of_nonneg_left h (sq_nonneg _)

/-- Uniform macroscopic bound for the unmodified minimizer, including
zero radius, arbitrary translation and the empty configuration. -/
theorem raw_disk (hb : B.correct) (hj : Margin J) (hm : ∀ n, minimum B n (F n))
    (hx : admissible N X) (he : energy B X = F N) (p x : Pt) (hr : 0 ≤ ρ) :
    raw N p X (fun t => if d2 t x ≤ ρ^2 then 1 else 0) ≤
      countC B * (ρ + 1/√(N:ℝ)) := by
  rcases Nat.eq_zero_or_pos N with rfl|hN
  · simpa [raw] using mul_nonneg (countC_pos hb).le hr
  have hn : 0 < √(N:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hN)
  have hg := disk_count hb hj hm hx.1 (ground_wide hb hm hx he)
    (scale (√(N:ℝ)) (p+x)) (mul_nonneg hn.le hr)
  rw [hx.2,he,sub_self,add_zero] at hg
  have hc : (bad X).filter (fun t => d2 (relocate Real.sqrt N p t) x ≤ ρ^2) ⊆
      (bad X).filter (fun t => d2 t (scale (√(N:ℝ)) (p+x)) ≤ (√(N:ℝ)*ρ)^2) := by
    intro t ht
    obtain ⟨ht,hd⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨ht,relocate_disk hn p x t hd⟩
  rw [raw,Finset.sum_boole]
  apply (mul_le_mul_of_nonneg_left
    ((Nat.cast_le.mpr (Finset.card_le_card hc)).trans hg) (one_div_nonneg.mpr hn.le)).trans_eq
  field_simp
  ring

end PlanarLJ.Cap.Count
