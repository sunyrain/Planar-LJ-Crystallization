import SelectionThree
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap

variable {B : Bulk ℝ} {F : ℕ → ℝ} {X : Config ℝ} {v : Pt} {N : ℕ}

/-- A one-sided interval cover of the projection. No connectedness is assumed. -/
def Screen (X : Config ℝ) (v : Pt) (L : List ℝ) : Prop :=
  ∀ x ∈ X, ∃ c ∈ L, dot x v < c ∧ c ≤ dot x v + 6

private theorem nearby {t : ℝ} (hg : Generic X t) (ht : 0 < t) (ht' : t < 1)
    {x : Pt} (hx : x ∈ X) :
    ∃ w ∈ freeList X t true, sx t x ≤ sx t w ∧ sx t w ≤ sx t x + 3 := by
  by_cases h : Vacant X t true x
  · exact ⟨x,freeList_mem.mpr ⟨hx,h⟩,le_rfl,by linarith⟩
  unfold Vacant at h
  push_neg at h
  obtain ⟨a,ha,b,hb,_,H,_⟩ := h
  obtain ⟨w,hw,hv,hle,_,_,_,_,hout,hleft,hright⟩ :=
    free_slot hg true (s := sx t x) ⟨a,ha,b,hb,H.lo,H.sector.1,H.endLo⟩
  exact ⟨w,freeList_mem.mpr ⟨hw,hv⟩,hle,
    by linarith only [ht',hleft,hright,sx_width ht.le hout]⟩

private theorem loose_cover (K : Comparison B Real.sqrt) (hv : unit v)
    (hn : X.Nodup) (hs : Loose X) :
    ∃ L, Screen X v L ∧ (L.length : ℝ) ≤ 1000000000000 * delta B X := by
  let ν : Pt := (v.2,-v.1)
  have hu : unit ν := by
    simp only [unit,norm2,dot,ν] at hv ⊢
    linarith
  have sep : PlanarLJ.Analysis.Sep (855/1000) X :=
    ⟨hn,fun x hx y hy hne => by linarith only [hs x hx y hy hne]⟩
  obtain ⟨t,ht,ht',hg,herr⟩ := small_shear ν X (show (0:ℝ) < 1 by norm_num)
  let Y := X.map (coord ν)
  refine ⟨(freeList Y t true).map (fun w => sx t w + 1),?_,?_⟩
  · intro x hx
    obtain ⟨w,hw,hl,hr⟩ := nearby hg ht ht' (List.mem_map_of_mem (f := coord ν) hx)
    refine ⟨_,List.mem_map_of_mem (f := fun w => sx t w + 1) hw,?_⟩
    have eq : sx t (coord ν x) = dot x v + t * dot x ν := by
      simp only [sx,coord_apply,perp,ν,dot]
      ring
    have he := abs_lt.mp (herr x hx)
    constructor <;> linarith only [eq,hl,hr,he.1,he.2]
  · have h := vacancy_lower K hg (coord_sep hu sep)
    rw [List.length_map,coord_energy hu] at h
    rw [List.length_map,delta,natR_real]
    change 445/1000 * ((freeList Y t true).length + ((freeList Y t false).length : ℝ)) ≤ _ at h
    linarith only [h,Nat.cast_nonneg (α := ℝ) (freeList Y t false).length,
      Nat.cast_nonneg (α := ℝ) (freeList Y t true).length]

private theorem pull_cover {Z : Config ℝ} {n : ℕ} (h : Edits B X Z n)
    (hz : ∃ L, Screen Z v L ∧ (L.length : ℝ) ≤ 1000000000000 * delta B Z) :
    ∃ L, Screen X v L ∧ (L.length : ℝ) ≤ 1000000000000 * delta B X := by
  induction h with
  | done => exact hz
  | @next X Y Z n step _ ih =>
    obtain ⟨L,hL,hc⟩ := ih hz
    obtain ⟨x,A,hp,hy⟩ := step.1
    refine ⟨(dot x v + 1)::L,?_,?_⟩
    · intro y h
      rcases List.mem_cons.mp (hp.mem_iff.mp h) with rfl | ha
      · exact ⟨_,List.mem_cons_self,by linarith,by linarith⟩
      have hm : y ∈ Y := by
        rcases hy with rfl | ⟨p,rfl,_⟩
        · exact ha
        · exact List.mem_cons_of_mem _ ha
      obtain ⟨c,hc',hs⟩ := hL y hm
      exact ⟨c,List.mem_cons_of_mem _ hc',hs⟩
    · rw [List.length_cons,Nat.cast_add,Nat.cast_one]
      linarith only [hc,step.2.2]

theorem screen (hb : B.correct) (K : Comparison B Real.sqrt) (hv : unit v)
    (hn : X.Nodup) :
    ∃ L, Screen X v L ∧ (L.length : ℝ) ≤ 1000000000000 * delta B X := by
  obtain ⟨_,_,h,hz,hs⟩ :=
    finiteImprovement realField hb (packingFrom11 realField packing_eleven) X hn
  exact pull_cover h (loose_cover K hv hz hs)

/-- The length of a protrusion is paid for by the excess of any sublist
containing all the sites beyond the cut. The base point is essential. -/
theorem cut_width (hb : B.correct) (K : Comparison B Real.sqrt)
    {m : ℝ} (hm : minimum B N m) (hx : admissible N X) (he : energy B X = m)
    (hv : unit v) {p q : Pt} (hp : p ∈ X) (hq : q ∈ X) {a : ℝ}
    (hl : dot p v ≤ a) {W : Config ℝ} (hn : W.Nodup)
    (hw : ∀ x ∈ X, a < dot x v → x ∈ W) :
    dot q v ≤ a + 8000000000000 * delta B W := by
  obtain ⟨L,hL,hc⟩ := screen hb K hv hn
  have h : dot q v / 2 ≤ a / 2 + 4 * natR L.length := by
    apply intervalCount (fun c : ℝ => c/2) L
    intro s hs ht
    obtain ⟨x,hx',h₁,h₂⟩ :=
      projectionGap hb hm hx he hv hp hq (t := 2*s) (by linarith) (by linarith)
    obtain ⟨c,hc',h₃,h₄⟩ := hL x (hw x hx' (by linarith))
    exact ⟨c,hc',by linarith,by linarith⟩
  rw [natR_real] at h
  linarith only [h,hc]

end PlanarLJ.Cap
