import GlueUpper
open PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction
noncomputable section
namespace PlanarLJ.RealCheck

open MeasureTheory Filter Topology Set

/-- Each transverse section is crossed with room to spare by a finite
chain of bonds. The chain is allowed to depend on the section. -/
def BondSpan (ν : Pt) (X : Config ℝ) (R : ℝ) : Prop :=
  ∀ s, -R ≤ s → s ≤ R → ∃ p : ℕ → Pt, ∃ n : ℕ,
    (∀ i, i ≤ n → p i ∈ X) ∧
    (∀ i, i < n → bond (p i) (p (i+1))) ∧
    cross ν (p 0) ≤ s-1 ∧ s+1 ≤ cross ν (p n)

private theorem path_cross (f : ℕ → ℝ) (n : ℕ) {s : ℝ} (h : f 0 < s) (h' : s ≤ f n) :
    ∃ i, i < n ∧ f i < s ∧ s ≤ f (i+1) := by
  induction n with
  | zero => exact False.elim (h.not_ge h')
  | succ k ih =>
    rcases lt_or_ge (f k) s with he|he
    · exact ⟨k,by omega,he,h'⟩
    obtain ⟨i,hi,hh⟩ := ih he
    exact ⟨i,by omega,hh⟩

theorem span_hit {ν : Pt} {X : Config ℝ} {R t : ℝ} (hu : unit ν)
    (hs : Sep (855/1000) X) (h : BondSpan ν X R) (ht : ∀ x ∈ X, |t*dot x ν| < 1)
    (s : ℝ) (hl : -R ≤ s) (hr : s ≤ R) : EdgeHit (X.map (coord ν)) t s := by
  obtain ⟨p,n,hm,hb,h₁,h₂⟩ := h s hl hr
  have he (i : ℕ) : proj ν t (p i) = cross ν (p i)+t*dot (p i) ν := by
    unfold proj sx
    rw [coord_fst]
    rfl
  obtain ⟨i,hi,ha,hb'⟩ := path_cross (fun i => proj ν t (p i)) n (s:=s)
    (by simp only [he]; linarith [(abs_lt.mp (ht _ (hm 0 (by omega)))).2])
    (by simp only [he]; linarith [(abs_lt.mp (ht _ (hm n le_rfl))).1])
  have h₃ := List.mem_map_of_mem (f:=coord ν) (hm i hi.le)
  have h₄ := List.mem_map_of_mem (f:=coord ν) (hm (i+1) hi)
  have h₅ : bond (coord ν (p i)) (coord ν (p (i+1))) := by
    rw [bond,coord_metric hu]
    exact hb i hi
  exact ⟨_,h₃,_,h₄,⟨bond_edge (coord_sep hu hs) h₃ h₄ h₅,ha.trans_le hb'⟩,ha,hb'⟩

theorem span_side {X : Config ℝ} {R t : ℝ} (hg : Generic X t) (ht : 0 ≤ t) (hr : 0 ≤ R)
    (h : ∀ s, -R ≤ s → s ≤ R → EdgeHit X t s) (u : Bool) :
    2*R ≤ (freeList X t u).length*(131/100*(1+t)) := by
  let d := 131/100*(1+t)
  let e : Pt := (1,0)
  have he : unit e := by norm_num [unit,e,norm2,dot]
  let U (w : Pt) := stripSet e 0 (sx t w-d) (sx t w)
  have hm (w : Pt) : volume.real (U w) = d := by
    have hd : 0 ≤ d := by unfold d; positivity
    unfold U
    rw [strip_area he _ (sub_le_self _ hd)]
    ring
  have hh := area_cover (strip_compact he 0 (-R) R)
    (integrable_zero Pt ℝ volume) (fun _ => le_rfl) (freeList X t u) U
    (fun _ => strip_compact he _ _ _) hm (by
      intro x hx
      obtain ⟨⟨h₁,h₂⟩,h₃⟩ := mem_strip.mp hx
      obtain ⟨w,hw,hv,hh,a,_,b,_,h',ha,hb⟩ := free_slot hg u (h _ h₁ h₂)
      exact Or.inr ⟨w,freeList_mem.mpr ⟨hw,hv⟩,mem_strip.mpr
        ⟨⟨by unfold d; linarith only [sx_width ht h',ha,hb],hh⟩,h₃⟩⟩)
  rw [strip_area he _ (by linarith),integral_zero,zero_add] at hh
  change _ ≤ _*d
  linarith only [hh]

theorem small_shear (ν : Pt) (X : Config ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t, 0 < t ∧ t < δ ∧ Generic (X.map (coord ν)) t ∧ ∀ x ∈ X, |t*dot x ν| < 1 := by
  obtain ⟨M,hM⟩ := (X.finite_toSet.image (fun x => |dot x ν|)).bddAbove
  have hd : 0 < |M|+1 := by positivity
  obtain ⟨t,ht,ht',hg⟩ := near_generic (X.map (coord ν)) (lt_min hδ (one_div_pos.mpr hd))
  refine ⟨t,ht,(lt_min_iff.mp ht').1,hg,?_⟩
  intro x hx
  have hm : |dot x ν| ≤ M := hM (mem_image_of_mem _ hx)
  rw [abs_mul,abs_of_pos ht]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by linarith [le_abs_self M]) ht.le)
    ((lt_div_iff₀ hd).mp (lt_min_iff.mp ht').2)

/-- A discrete lower bound that does not require a labelled limit. -/
theorem span_lower {B : Bulk ℝ} (K : Comparison B Real.sqrt)
    {ν : Pt} {X : Config ℝ} {R : ℝ} (hu : unit ν) (hs : Sep (855/1000) X)
    (hr : 0 ≤ R) (h : BondSpan ν X R) :
    (89/131)*(2*R) ≤ energy B X-X.length*eStar B := by
  let E := energy B X-X.length*eStar B
  have aux {δ : ℝ} (hδ : 0 < δ) : (89/131)*(2*R) ≤ (1+δ)*E := by
    obtain ⟨t,ht,ht',hg,ht''⟩ := small_shear ν X hδ
    have he := vacancy_lower K hg (coord_sep hu hs)
    rw [List.length_map,coord_energy hu] at he
    have hp : 0 ≤ E := le_trans (by positivity) he
    have hh := span_side hg ht.le hr (span_hit hu hs h ht'')
    have h₁ := mul_le_mul_of_nonneg_right ht'.le hp
    unfold E at *
    linarith only [hh true,hh false,h₁,
      mul_le_mul_of_nonneg_left he (by linarith : 0 ≤ 1+t)]
  apply ge_of_tendsto (show Tendsto (fun x : ℝ => (1+x)*E) (𝓝[>] 0) (𝓝 E) by
      simpa using (((continuous_const.add continuous_id').mul continuous_const :
        Continuous (fun x : ℝ => (1+x)*E)).continuousWithinAt (x:=0) (s:=Ioi 0)).tendsto)
  exact eventually_mem_nhdsWithin.mono (fun _ h' => aux h')

end PlanarLJ.RealCheck
