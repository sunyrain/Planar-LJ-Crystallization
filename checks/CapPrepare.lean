import CapProof
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap

variable {B : Bulk ℝ} {F : ℕ → ℝ} {N : ℕ} {X Y : Config ℝ}

theorem edit_displacement {n : ℕ} (h : Edits B X Y n) (z : Pt) (hz : z ∈ Y) :
    ∃ x ∈ X, dist z x ≤ n := by
  induction h with
  | done => exact ⟨z,hz,by simp⟩
  | @next X Y Z n step _ ih =>
    obtain ⟨y,hy,hd⟩ := ih hz
    obtain ⟨x,A,hp,he⟩ := step.1
    rw [Nat.cast_succ]
    rcases he with rfl|⟨t,rfl,ht,_⟩
    · exact ⟨y,hp.mem_iff.mpr (List.mem_cons_of_mem x hy),by linarith⟩
    rcases List.mem_cons.mp hy with rfl | hy'
    · have he' : dist y x ≤ 1 := by
        rw [dist_comm]
        nlinarith only [(distance_bounds x y).1,ht]
      exact ⟨x,hp.mem_iff.mpr List.mem_cons_self,(dist_triangle z y x).trans (add_le_add hd he')⟩
    exact ⟨y,hp.mem_iff.mpr (List.mem_cons_of_mem x hy'),by linarith⟩

theorem ground_span (hb : B.correct) (K : Comparison B Real.sqrt)
    (hm : ∀ n, minimum B n (F n)) (hx : admissible N X) (he : energy B X = F N)
    {p x : Pt} (hp : p ∈ X) (hx' : x ∈ X) :
    dist x p ≤ capC B * √(N:ℝ) := by
  have hN : 1 ≤ (N:ℝ) := by
    rw [← hx.2]
    exact_mod_cast List.length_pos_of_mem hp
  have hr : 1 ≤ √(N:ℝ) := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by simpa using hN)
  have h (a b : Pt) (ha : a ∈ X) (hb' : b ∈ X) (v : Pt) (hv : unit v) :
      dot b v ≤ dot a v + capC B * √(N:ℝ) := by
    apply cap_bound hb K hm hx he hv ha hb' le_rfl hr
    rw [Real.sq_sqrt (by positivity)]
    have hu := sumCompare X (fun x => if dot a v < dot x v then (1:ℝ) else 0)
      (fun _ => 1) (by intro y _; dsimp only; split <;> norm_num)
    rwa [sumConst,natR_real,hx.2,mul_one] at hu
  have hn (v : Pt) (hv : unit v) : |dot x v-dot p v| ≤ capC B * √(N:ℝ) := by
    rw [abs_le]
    constructor <;> linarith only [h p x hp hx' v hv,h x p hx' hp v hv]
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
  exact max_le (by simpa [dot] using hn (1,0) (by norm_num [unit,norm2,dot]))
    (by simpa [dot] using hn (0,1) (by norm_num [unit,norm2,dot]))

def editsLimit (B : Bulk ℝ) := (1000000000000*upperC B)^2

theorem prepare_one (hb : B.correct) (K : Comparison B Real.sqrt)
    (hm : ∀ n, minimum B n (F n)) (hx : admissible N X) (he : energy B X = F N)
    (hn : 0 < N) :
    ∃ Y : Layer, Y.ε = 1/√(N:ℝ) ∧ Loose Y.X ∧
      (∃ n, Edits B X Y.X n ∧ (n:ℝ) ≤ editsLimit B) ∧
      (∀ z ∈ Y.X, dist (Y.point z) origin ≤ capC B + editsLimit B) := by
  obtain ⟨Z,n,hed,hnod,hlo,hs⟩ := groundEdits realField hb
    (packingFrom11 realField packing_eleven) hm hx he
  obtain ⟨p,hp⟩ := List.exists_mem_of_length_pos (by rw [hx.2]; exact hn : 0 < X.length)
  have hs' : (n:ℝ) ≤ editsLimit B := by rw [natR_real] at hs; exact hs
  have hN : 1 ≤ (N:ℝ) := by exact_mod_cast hn
  have hr : 1 ≤ √(N:ℝ) := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by simpa using hN)
  let ε := 1/√(N:ℝ)
  have ep : 0 < ε := by unfold ε; positivity
  have ez : ε ≤ 1 := div_le_one_of_le₀ hr (by positivity)
  have hsep : PlanarLJ.Analysis.Sep (1/2) Z :=
    ⟨hnod,fun x hx' y hy hne => by linarith only [hlo x hx' y hy hne]⟩
  refine ⟨⟨Z,hsep,ε,ep,scale ε p⟩,rfl,hlo,⟨n,hed,hs'⟩,?_⟩
  intro z hz
  obtain ⟨x,hx',hdis⟩ := edit_displacement hed z hz
  have ht := (dist_triangle z x p).trans
    (add_le_add hdis (ground_span hb K hm hx he hp hx'))
  have heq : dist (csub (scale ε z) (scale ε p)) origin = ε * dist z p := by
    rw [Prod.dist_eq,Prod.dist_eq]
    simp only [csub,scale,origin,Real.dist_eq,sub_zero,← mul_sub,abs_mul,abs_of_pos ep]
    rw [mul_max_of_nonneg _ _ ep.le]
  change dist (csub (scale ε z) (scale ε p)) origin ≤ _
  rw [heq]
  have hr' : ε * √(N:ℝ) = 1 := div_mul_cancel₀ _ (by positivity)
  linarith only [mul_le_mul_of_nonneg_left ht ep.le,congrArg (fun x => capC B*x) hr',
    mul_le_of_le_one_left (Nat.cast_nonneg (α := ℝ) n) ez,hs']

theorem prepare_sequence (hb : B.correct) (K : Comparison B Real.sqrt)
    (hm : ∀ n, minimum B n (F n)) {X : ℕ → Config ℝ}
    (hx : GroundSequence B F X) {h : ℕ → ℕ} (hi : Increasing h) :
    ∃ Y : ℕ → Layer, Prepared B X h Y ∧ ∀ᶠ j in atTop,
      Loose (Y j).X ∧ (∃ n, Edits B (X (h j)) (Y j).X n ∧ (n:ℝ) ≤ editsLimit B) ∧
      (∀ z ∈ (Y j).X, dist ((Y j).point z) origin ≤ capC B + editsLimit B) := by
  have H (j : ℕ) : ∃ Y : Layer, 0 < h j →
      Y.ε = 1/√(h j:ℝ) ∧ Loose Y.X ∧
      (∃ n, Edits B (X (h j)) Y.X n ∧ (n:ℝ) ≤ editsLimit B) ∧
      (∀ z ∈ Y.X, dist (Y.point z) origin ≤ capC B + editsLimit B) := by
    by_cases hn : 0 < h j
    · obtain ⟨Y,hy⟩ := prepare_one hb K hm (hx (h j)).1 (hx (h j)).2 hn
      exact ⟨Y,fun _ => hy⟩
    exact ⟨⟨[],⟨by simp,by simp⟩,1,by norm_num,origin⟩,fun h' => (hn h').elim⟩
  choose Y hY using H
  have hp : ∀ᶠ j in atTop, 0 < h j := (eventually_gt_atTop 0).mono (fun j hj => hj.trans_le (grows hi j))
  refine ⟨Y,?_,hp.mono fun j hj => (hY j hj).2⟩
  filter_upwards [hp] with j hj
  obtain ⟨hε,_,⟨n,hn,_⟩,_⟩ := hY j hj
  exact ⟨hε,n,hn⟩

end PlanarLJ.Cap
