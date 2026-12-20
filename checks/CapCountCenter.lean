import CapField
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap
namespace Count
open Smooth Classical
variable {B : Bulk ℝ} {J : KernelData B} {S : Surface ℝ} {F : ℕ → ℝ}
  {X : ℕ → Config ℝ} {h : ℕ → ℕ} {p : ℕ → Pt} {Y : ℕ → Layer} {u : Pt} {e : ℝ}
  {Λ μ : Measure Pt} {z : Pt → Pt}

def centered (Y : ℕ → Layer) (p : ℕ → Pt) (j : ℕ) : Layer := {Y j with p := p j}

theorem point_distance (Z : Layer) (x y : Pt) :
    dist (Z.point x) (Z.point y) = Z.ε*dist x y := by
  rw [Prod.dist_eq,Prod.dist_eq]
  simp only [Layer.point,csub,scale,Real.dist_eq,sub_sub_sub_cancel_right,
    ← mul_sub,abs_mul,abs_of_pos Z.pos,mul_max_of_nonneg _ _ Z.pos.le]

/-- The translations used for weak convergence can be kept without
any additional alignment. Only one site near the origin is needed. -/
theorem recenter (hb : B.correct) (K : Comparison B Real.sqrt)
    (hm : ∀ n, minimum B n (F n)) (hs : S.correct B Real.sqrt)
    (hu : unit u) (hx : GroundSequence B F X) (hi : Increasing h)
    (hw : Occupation B S X h p u) (hp : Prepared B X h Y) (hy : Confined B h Y e) :
    Confined B h (centered Y p) e := by
  have hδ : 0 < editsLimit B/2 := by
    have ht := positiveUpper hb
    unfold editsLimit
    positivity
  have hclose := close_of_occupation hb K hm hs hu hx hi hw _ hδ
  refine ⟨hi,?_,hy.energy⟩
  filter_upwards [hy.control,hp,hy.mesh.eventually_lt_const (show (0:ℝ) < 1/2 by norm_num),
    eventually_atTop.mpr hclose] with j hc hj hε hw'
  refine ⟨hc.1,hc.2.1,hc.2.2.1,hc.2.2.2.1,?_⟩
  intro t ht
  obtain ⟨a,ha,hnear⟩ := hw'.2 origin (crystalZero (interior_direct hb K hs.1))
  obtain ⟨b,hb',rfl⟩ := List.mem_map.mp ha
  obtain ⟨_,n,hed⟩ := hj
  obtain ⟨x,hm',hd⟩ := edit_displacement hed t ht
  have hn := editBudget realField hb hm (hx _).1 (hx _).2 (Y j).sep.1 hed
  rw [natR_real] at hn
  have hl := ground_span hb K hm (hx _).1 (hx _).2 hb' hm'
  let Z := centered Y p j
  have heq : Z.point b = relocate Real.sqrt (h j) (p j) b := by
    simp only [Z,centered,Layer.point,relocate,natR_real,hc.1]
  have hn' : dist (Z.point b) origin ≤ editsLimit B/2 := by
    rw [heq]
    exact le_of_sq_le_sq ((distance_bounds _ _).1.trans (by rw [sq (editsLimit B / 2)]; exact hnear.le)) hδ.le
  have hnorm : Z.ε * √(h j:ℝ) = 1 := by
    have ht' := Z.pos
    change 0 < (Y j).ε at ht'
    rw [hc.1] at ht'
    have hg : √(h j:ℝ) ≠ 0 := by intro hn'; rw [hn',div_zero] at ht'; exact lt_irrefl _ ht'
    change (Y j).ε * _ = _
    rw [hc.1,div_mul_cancel₀ _ hg]
  apply (dist_triangle (Z.point t) (Z.point b) origin).trans
  rw [point_distance]
  have h₁ := mul_le_mul_of_nonneg_left ((dist_triangle t x b).trans (add_le_add hd hl)) Z.pos.le
  have h₂ := mul_le_mul (show Z.ε ≤ 1/2 from hε.le)
    (show (n:ℝ) ≤ editsLimit B from hn) (Nat.cast_nonneg _) (by norm_num)
  linarith only [h₁,h₂,hn',congrArg (fun y => capC B*y) hnorm]

end Count

end PlanarLJ.Cap
