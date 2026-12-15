import PolyFrame
open PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction
noncomputable section
namespace PlanarLJ.RealCheck


structure Patch where
  l : ℝ
  m : ℕ
  X : Config ℝ
  k : ℕ
  deriving Inhabited

def pitch (p : Patch) := p.l-9
def inset (p : Patch) := p.l/2-10
def patchLoss (l m : ℝ) := 720000*(l^2/m^4) + 14904*(m+2)^2

structure PatchOK (B : Bulk ℝ) (P : Poly) (J : ℕ) (ε : ℝ) (ν : Pt) (p : Patch) : Prop where
  shape : admissibleCell B Real.sqrt ν p.l p.X
  size : GlueSize p.l p.m
  wide : GlueSize p.l ((p.m:ℝ)+2)
  depth : 2*(J:ℝ)+30 ≤ p.m
  bill : cellPartial B ν p.l p.X p.k + patchLoss p.l p.m ≤ (1+ε)*pitch p*P.c ν

/-- Approximation by one finite-cutoff cell. Both the infimum and the
lower limit in the original definition are used in their given order. -/
theorem near_tension {B : Bulk ℝ} {ν : Pt} {c δ : ℝ}
    (hc : tension B Real.sqrt ν c) (hd : 0 < δ) (D : ℝ) (hD : 0 < D) :
    ∃ l : ℝ, D ≤ l ∧ ∃ X, admissibleCell B Real.sqrt ν l X ∧
      ∃ k, cellPartial B ν l X k ≤ (c+δ)*l := by
  obtain ⟨f,⟨L,_,hf⟩,_,hl⟩ := hc
  obtain ⟨l,h,hv⟩ := hl (δ/3) (by positivity) (max D L)
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp h
  have ht := hD.trans_le h₁
  obtain ⟨q,⟨X,hX,hq⟩,h'⟩ := (hf l h₂).2.2 (δ*l/3) (by positivity)
  obtain ⟨k,hk⟩ := hq (δ*l/3) (by positivity)
  have hs := hk k le_rfl
  simp only [Model.close,abs_modR,abs_lt] at hs
  exact ⟨l,h₁,X,hX,k,by linarith only [hs.2,h',(div_lt_iff₀ ht).mp hv]⟩

theorem patch_loss_estimate {l m : ℝ} (hm : 20 ≤ m) (hl : m^3 ≤ l) (hu : l < (m+1)^3) :
    patchLoss l m ≤ 2000000*m^2 := by
  have h := cube_loss hm hl hu
  unfold glueLoss at h
  unfold patchLoss
  nlinarith only [h,hm,sq_nonneg (m-1)]

theorem choose_patch {B : Bulk ℝ} (P : Poly) {ν : Pt} (hn : ν ∈ P.F)
    (hc : CellLaw B Real.sqrt P.c) (J : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ p, PatchOK B P J ε ν p := by
  let δ := ε*P.c ν/4
  have hp := absolute_unit hn
  have hd : 0 < δ := by unfold δ; positivity
  let u := 2*(J:ℝ)+30+2000000/δ
  have hu : 20 ≤ u := by
    unfold u
    have : 0 < 2000000/δ := by positivity
    linarith
  obtain ⟨l,hl,X,hx,k,hk⟩ := near_tension (hc ν (P.normal _ hn)) hd ((u+1)^3)
    (by exact pow_pos (by linarith : 0 < u+1) 3)
  have h₀ : 8000 ≤ l := by
    linarith only [hl,pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 20) (show 20 ≤ u+1 by linarith) 3]
  obtain ⟨m,hm,h₁,h₂⟩ := cube_scale h₀
  have h3 : u ≤ m := by
    by_contra! h
    linarith only [h₂,hl,pow_le_pow_left₀ (by positivity : 0 ≤ (m:ℝ)+1)
      (show (m:ℝ)+1 ≤ u+1 by linarith) 3]
  have h4 : 2*(J:ℝ)+30 ≤ m := by
    unfold u at h3
    linarith [show 0 < 2000000/δ by positivity]
  have h5 : 2000000 ≤ m*δ := by
    apply (div_le_iff₀ hd).mp
    unfold u at h3
    linarith
  have hg := cube_glue hm h₁
  have hg' : GlueSize l ((m:ℝ)+2) := by
    have h₅ : 20*(m:ℝ)^2 ≤ l := by
      linarith only [h₁,mul_le_mul_of_nonneg_right hm (sq_nonneg (m:ℝ))]
    refine ⟨by linarith,Real.le_sqrt_of_sq_le ?_,?_⟩ <;> nlinarith
  refine ⟨⟨l,m,X,k⟩,hx,hg,hg',h4,?_⟩
  have h6 : 2000000*(m:ℝ)^2 ≤ δ*l := by
    linarith only [mul_le_mul_of_nonneg_right h5 (sq_nonneg (m:ℝ)),mul_le_mul_of_nonneg_left h₁ hd.le]
  have h7 : 9*P.c ν ≤ δ*l := by nlinarith [h6,(P.price _ hn).2]
  have h8 : 9*ε*P.c ν ≤ δ*l := by
    have h9 := mul_le_mul_of_nonneg_right h₀ hd.le
    unfold δ at *
    linarith only [h9,hd]
  change cellPartial B ν l X k + patchLoss l m ≤ (1+ε)*(l-9)*P.c ν
  have h9 := patch_loss_estimate hm h₁ h₂
  unfold δ at hk h6 h7 h8
  linarith only [hk,h6,h7,h8,h9]

end PlanarLJ.RealCheck
