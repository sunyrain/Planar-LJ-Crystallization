import CapWeighted
import CapDegreeCount
import CapStrain
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap
open Classical

variable {B : Bulk ℝ} {X Z : Config ℝ} {t : Triple} {x y : Pt} {n : ℕ}

/-- Each operation can remove at most one of the original positions. -/
theorem edits_lost (he : Edits B X Z n) :
    (X.toFinset \ Z.toFinset).card ≤ n := by
  induction he with
  | done => simp
  | @next X Y Z n step _ ih =>
    obtain ⟨x,L,hp,h⟩ := step.1
    have hs : X.toFinset \ Z.toFinset ⊆ insert x (Y.toFinset \ Z.toFinset) := by
      intro p h'
      obtain ⟨hp',hz⟩ := Finset.mem_sdiff.mp h'
      rcases List.mem_cons.mp (hp.mem_iff.mp (List.mem_toFinset.mp hp')) with rfl|hl
      · exact Finset.mem_insert_self _ _
      refine Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr ?_,hz⟩)
      rcases h with rfl|⟨u,rfl,_⟩
      · exact hl
      exact List.mem_cons_of_mem u hl
    exact (Finset.card_le_card hs).trans ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ ih))

private theorem penalty_one (h : bond x y) : penal Real.sqrt (d2 x y) ≤ 1 := by
  obtain ⟨hl,hu⟩ := h
  have hd : (98/100:ℝ)^2 ≤ d2 x y := by linarith
  have hq := pow_le_pow_left₀ (by norm_num) hd 4
  have ha : 98/100 ≤ Real.sqrt (d2 x y) :=
    (Real.le_sqrt (by norm_num) (by linarith)).mpr hd
  have hb : Real.sqrt (d2 x y) ≤ 102/100 := by
    rw [Real.sqrt_le_iff]
    constructor <;> linarith
  rw [penal,div_le_iff₀ (by linarith only [hq])]
  nlinarith only [hq,mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]

def intact (Z : Config ℝ) (t : Triple) (x y : Pt) :=
  if x ∈ corners t ∧ y ∈ corners t then reserve Real.sqrt Z x y else 0

def faceReserve (Z : Config ℝ) (t : Triple) :=
  ∑ x ∈ Z.toFinset, ∑ y ∈ Z.toFinset, intact Z t x y

theorem intact_nonneg (Z : Config ℝ) (t : Triple) (x y : Pt) :
    0 ≤ intact Z t x y := by
  unfold intact
  split
  · exact reservePos _ _ _ _
  exact le_rfl

private theorem survives (hs : Loose Z) (hz : corners t ⊆ Z.toFinset)
    (hx : x ∈ corners t) (hy : y ∈ corners t) (hb : bond x y) :
    penal Real.sqrt (d2 x y) ≤ faceReserve Z t := by
  have hn : x ≠ y := by
    rintro rfl
    norm_num [bond,d2,norm2,dot,csub] at hb
  have hg : Gabriel Z x y := by
    obtain ⟨_,hu⟩ := hb
    refine ⟨hn,by unfold short; linarith,?_⟩
    intro z hz' h₁ h₂
    linarith only [hu,hs x (List.mem_toFinset.mp (hz hx)) z hz' h₁.symm,
      hs y (List.mem_toFinset.mp (hz hy)) z hz' h₂.symm]
  have hp : intact Z t x y = penal Real.sqrt (d2 x y) := by
    rw [intact,if_pos ⟨hx,hy⟩,reserve,if_pos hg]
  rw [← hp]
  exact (Finset.single_le_sum (f := intact Z t x) (fun u _ => intact_nonneg Z t x u)
    (hz hy)).trans (Finset.single_le_sum (f := fun u => ∑ v ∈ Z.toFinset, intact Z t u v)
      (fun u _ => Finset.sum_nonneg (fun v _ => intact_nonneg Z t u v)) (hz hx))

def missed (X Z : Config ℝ) (t : Triple) :=
  ∑ x ∈ X.toFinset \ Z.toFinset, if x ∈ corners t then (1:ℝ) else 0

theorem charge_strain (hs : Loose Z) (ht : t ∈ triples X) :
    strain t ≤ 3*faceReserve Z t + 3*missed X Z t := by
  obtain ⟨⟨_,_,_,_,ha,hb,hc⟩,_⟩ := mem_triples.mp ht
  have hp : 0 ≤ missed X Z t := Finset.sum_nonneg (fun x _ => by split <;> norm_num)
  by_cases hz : corners t ⊆ Z.toFinset
  · have hx : t.1 ∈ corners t := by simp [corners]
    have hy : t.2.1 ∈ corners t := by simp [corners]
    have hw : t.2.2 ∈ corners t := by simp [corners]
    unfold strain
    linarith only [hp,survives hs hz hx hy ha,survives hs hz hy hw hb,survives hs hz hw hx hc]
  obtain ⟨x,hx,hn⟩ := Finset.not_subset.mp hz
  have he : 1 ≤ missed X Z t := by
    have h := Finset.single_le_sum (f := fun x => if x ∈ corners t then (1:ℝ) else 0)
      (fun x _ => by dsimp only; split <;> norm_num) (Finset.mem_sdiff.mpr ⟨(triple_corners ht).2 hx,hn⟩)
    simp only [if_pos hx] at h
    exact h
  have hq : 0 ≤ faceReserve Z t :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => intact_nonneg Z t x y
  unfold strain
  linarith only [he,hq,penalty_one ha,penalty_one hb,penalty_one hc]

end PlanarLJ.Cap
