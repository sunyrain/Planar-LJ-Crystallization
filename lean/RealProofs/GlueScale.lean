import GlueLower
open PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction
noncomputable section
namespace PlanarLJ.RealCheck


/-- Choose an integral distance comparable to the cube root. -/
theorem cube_scale {l : ℝ} (hl : 8000 ≤ l) :
    ∃ m : ℕ, 20 ≤ (m:ℝ) ∧ (m:ℝ)^3 ≤ l ∧ l < ((m:ℝ)+1)^3 := by
  have hw : ∃ n : ℕ, l < (n:ℝ)^3 := by
    obtain ⟨n,hn⟩ := exists_nat_gt l
    have h1 : (1:ℝ) ≤ n := by linarith
    exact ⟨n,hn.trans_le (by simpa using pow_le_pow_right₀ h1 (by decide : 1 ≤ 3))⟩
  have h := Nat.find_spec hw
  cases he : Nat.find hw with
  | zero =>
    rw [he] at h
    norm_num at h
    linarith
  | succ m =>
    have hm := Nat.find_min hw (m:=m) (by omega)
    rw [he,Nat.cast_succ] at h
    refine ⟨m,?_,le_of_not_gt hm,h⟩
    by_contra! hn
    have hn' : m < 20 := by exact_mod_cast hn
    have hu : (m:ℝ)+1 ≤ 20 := by exact_mod_cast (show m+1 ≤ 20 by omega)
    linarith only [hl,h,pow_le_pow_left₀ (by positivity) hu 3]

theorem cube_glue {l m : ℝ} (hm : 20 ≤ m) (hl : m^3 ≤ l) : GlueSize l m := by
  have h1 : 20*m^2 ≤ l := by linarith only [hl,mul_le_mul_of_nonneg_right hm (sq_nonneg m)]
  refine ⟨hm,?_,?_⟩
  · apply Real.le_sqrt_of_sq_le
    nlinarith
  nlinarith

theorem cube_loss {l m : ℝ} (hm : 20 ≤ m) (hl : m^3 ≤ l) (hu : l < (m+1)^3) :
    glueLoss l m + (89/262)*10 ≤ 1000000*m^2 := by
  have hp : 0 < m := by linarith
  have hl' : 0 ≤ l := le_trans (by positivity) hl
  have h1 : l ≤ (21/20*m)^3 :=
    hu.le.trans (pow_le_pow_left₀ (by positivity) (by linarith) 3)
  have h2 : l^2/m^4 ≤ (21/20:ℝ)^6*m^2 := by
    apply (div_le_iff₀ (by positivity : 0 < m^4)).mpr
    exact (pow_le_pow_left₀ hl' h1 2).trans (by apply le_of_eq; ring)
  unfold glueLoss
  nlinarith only [h2,hm,sq_nonneg (m-1)]

/-- O(l^(2/3)) finite-size loss, stated using an integral cube root. -/
theorem cubic_floor {B : Bulk ℝ} (K : Comparison B Real.sqrt)
    {ν : Pt} {l v : ℝ} (hb : B.correct) (hu : unit ν)
    (hl : 8000 ≤ l) (hf : cellInf B Real.sqrt ν l v) :
    ∃ m : ℕ, 20 ≤ (m:ℝ) ∧ (m:ℝ)^3 ≤ l ∧ l < ((m:ℝ)+1)^3 ∧
      (89/262)*l-1000000*(m:ℝ)^2 ≤ v := by
  obtain ⟨m,hm,h₁,h₂⟩ := cube_scale hl
  refine ⟨m,hm,h₁,h₂,?_⟩
  linarith only [cell_inf_floor K hb hu (cube_glue hm h₁) hf,cube_loss hm h₁ h₂]

theorem cell_tension_floor {B : Bulk ℝ} (K : Comparison B Real.sqrt)
    {ν : Pt} {c : ℝ} (hb : B.correct) (hu : unit ν) (hc : tension B Real.sqrt ν c) :
    89/262 ≤ c := by
  obtain ⟨f,⟨u,_,hf⟩,_,hd⟩ := hc
  by_contra! hn
  let ε := (89/262-c)/3
  have hε : 0 < ε := by unfold ε; linarith
  let p := 1000000/ε
  have hp : 0 < p := by unfold p; positivity
  obtain ⟨l,hl,hv⟩ := hd ε hε (max u (max 8000 ((p+1)^3)))
  obtain ⟨hu',h₀⟩ := max_le_iff.mp hl
  obtain ⟨hl',hp'⟩ := max_le_iff.mp h₀
  obtain ⟨m,_,h₁,h₂,h₃⟩ := cubic_floor K hb hu hl' (hf l hu')
  have hm : p ≤ (m:ℝ) := by
    by_contra! h
    have := pow_le_pow_left₀ (by positivity : 0 ≤ (m:ℝ)+1)
      (show (m:ℝ)+1 ≤ p+1 by linarith) 3
    linarith only [this,hp',h₂]
  have h₄ := mul_le_mul_of_nonneg_right ((div_le_iff₀ hε).mp hm) (sq_nonneg (m:ℝ))
  have h₅ := mul_le_mul_of_nonneg_left h₁ hε.le
  have hl₀ : 0 < l := by linarith
  have h₆ := (div_lt_iff₀ hl₀).mp hv
  have h₇ : c+ε = 89/262-2*ε := by unfold ε; ring
  rw [h₇] at h₆
  linarith only [h₃,h₄,h₅,h₆,mul_pos hε hl₀]

end PlanarLJ.RealCheck
