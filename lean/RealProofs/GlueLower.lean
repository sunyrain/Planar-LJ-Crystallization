import GluePath
open PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction
noncomputable section
namespace PlanarLJ.RealCheck


theorem glued_span {B : Bulk ℝ} {ν a d : Pt} {l m : ℝ} {X : Config ℝ} {N : ℕ}
    (hb : B.correct) (hu : unit ν) (hg : GlueSize l m) (hs : Stride B ν l a d)
    (hc : admissibleCell B Real.sqrt ν l X) :
    BondSpan ν (copies a d X N).toList (((N:ℝ)-1)*cross ν a) := by
  intro s hlo hhi
  have hp : 0 < cross ν a := by linarith [hg.large,hs.ay]
  obtain ⟨i,hi,hf,h₁,h₂⟩ := central_near hp hlo hhi
  obtain ⟨z,hz,hzn,hzn',hzy,hzy'⟩ := lattice_near hb hu (-l/2) (s-i.1*cross ν a)
  obtain ⟨e,he,hen,het⟩ := tangent_step hb hu
  let p (j : ℕ) := place a d i (stepSite z e j)
  refine ⟨p,20,?_,?_,?_,?_⟩
  · intro j hj
    have h := step_close hu hen z hj
    apply Finset.mem_toList.mpr
    apply bottom_in hi hg hs hc
    · exact latticePlus hz (lattice_zsmul he _)
    · constructor <;> linarith only [h.1,hzn,hzn']
    constructor <;> linarith only [h.2,hzy,hzy',hs.ay,h₁,h₂]
  · intro j _
    unfold p bond
    rw [place_d2,step_metric hen]
    norm_num
  · unfold p
    rw [place_y,if_neg (by simp [hf]),step_cross]
    push_cast
    linarith only [hzy',het]
  unfold p
  rw [place_y,if_neg (by simp [hf]),step_cross]
  push_cast
  linarith only [hzy,het]

theorem glued_lower {B : Bulk ℝ} (K : Comparison B Real.sqrt)
    {ν a d : Pt} {l m : ℝ} {X : Config ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hb : B.correct) (hu : unit ν) (hg : GlueSize l m) (hs : Stride B ν l a d)
    (hc : admissibleCell B Real.sqrt ν l X) :
    (89/131)*(2*((N:ℝ)-1)*(l-10)) ≤
      energy B (copies a d X N).toList - (copies a d X N).toList.length*eStar B := by
  have hn : 0 ≤ (N:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast hN)
  have ht : 0 ≤ cross ν a := by linarith [hg.large,hs.ay]
  apply le_trans _ (span_lower K hu (copies_sep hb hu hg hs hc N)
    (mul_nonneg hn ht) (glued_span hb hu hg hs hc))
  linarith only [mul_le_mul_of_nonneg_left hs.ay.1 hn]

private theorem long_strip {q l : ℝ}
    (h : ∀ N : ℕ, 1 ≤ N → (89/131)*(2*((N:ℝ)-1)*(l-10)) ≤
      2*(2*(N:ℝ)+1)*q + 13248*l^2) : (89/262)*(l-10) ≤ q := by
  by_contra! hh
  have hp : 0 < 4*((89/262)*(l-10)-q) := by linarith
  obtain ⟨n,hn⟩ := exists_nat_gt
    ((13248*l^2+2*q+(89/131)*2*(l-10))/(4*((89/262)*(l-10)-q)))
  have he := (div_lt_iff₀ hp).mp hn
  have h' := h (n+1) (by omega)
  rw [Nat.cast_add,Nat.cast_one] at h'
  linarith only [h',he,hp]

/-- A finite-size lower bound for the cell energy. The exterior can be
cut off at any index. No asymptotic recovery sequence is assumed. -/
theorem cell_finite_floor {B : Bulk ℝ} (K : Comparison B Real.sqrt)
    {ν : Pt} {l : ℝ} {m : ℕ} {X : Config ℝ}
    (hb : B.correct) (hu : unit ν) (hg : GlueSize l m)
    (hc : admissibleCell B Real.sqrt ν l X) (k : ℕ) :
    (89/262)*(l-10)-glueLoss l m ≤ cellPartial B ν l X k := by
  obtain ⟨a,d,hs⟩ := choose_stride hb hu l
  apply sub_le_iff_le_add.mpr
  apply long_strip
  intro N hN
  exact (glued_lower K hN hb hu hg hs hc).trans (glued_upper hb hu hg hs hc N k)

theorem cell_inf_floor {B : Bulk ℝ} (K : Comparison B Real.sqrt)
    {ν : Pt} {l v : ℝ} {m : ℕ}
    (hb : B.correct) (hu : unit ν) (hg : GlueSize l m)
    (hf : cellInf B Real.sqrt ν l v) : (89/262)*(l-10)-glueLoss l m ≤ v := by
  by_contra! h
  obtain ⟨q,⟨X,hc,hl⟩,hq⟩ := hf.2.2 _ (sub_pos.mpr h)
  have hh := boundedLimit hl (cell_finite_floor K hb hu hg hc)
  linarith

end PlanarLJ.RealCheck
