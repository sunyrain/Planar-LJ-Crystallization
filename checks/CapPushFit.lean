import CapEarsField
import CapPushVanish
import CapPushBuild
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Push

open scoped ComplexConjugate
open Classical

/-- The edge label of a triangle, extended by zero to the other
triangles. Orienting good faces from their least vertex recovers
the label used by the particle model. -/
def tint (a b c : Pt) :=
  if bond a b ∧ bond b c ∧ bond c a then asComplex (sixth (csub b a)) else (0:ℂ)

def refEdge (z : ℂ) (a b : Pt) := z*conj (vec a b)

variable {X : Config ℝ} {a b c : Pt} {α β γ : ℝ}

theorem toll_bad (ha : 0 < len a b) (h : ¬bond a b) :
    4*PlanarLJ.LocalEnergy.gamma ≤ toll a b := by
  have hh : len a b ≤ 49/50 ∨ 51/50 ≤ len a b := by
    by_contra! hn
    exact h ⟨by nlinarith only [hn.1,len_sq a b],by nlinarith only [hn.2,len_sq a b,ha]⟩
  rw [toll,Flux.score]
  split
  · rename_i hu
    rcases hh with h₁|h₂
    · have ht := PlanarLJ.LocalEnergy.lower_band ha h₁
      rw [mul_div_assoc] at ht
      exact ht.trans (mul_le_mul_of_nonneg_right (by split <;> norm_num) (by positivity))
    rw [if_neg (by linarith : ¬len a b < 93/100),← mul_div_assoc]
    exact PlanarLJ.LocalEnergy.upper_band h₂ hu.le
  norm_num [Dcost,PlanarLJ.LocalEnergy.gamma]

theorem bad_mass (h : (Piece.face a b c α β γ).Shape)
    (hn : ¬(bond a b ∧ bond b c ∧ bond c a)) :
    1/200 ≤ (Piece.face a b c α β γ).mass := by
  have h₀ := PlanarLJ.LocalEnergy.constants.1
  rw [Piece.face_mass h.2.2.2.2.2.1]
  have h₁ := toll_nonneg a b
  have h₂ := toll_nonneg b c
  have h₃ := toll_nonneg c a
  rcases Classical.em (bond a b) with ha|ha
  · rcases Classical.em (bond b c) with hb|hb
    · linarith only [h₀,h₁,h₂,toll_bad h.2.2.1 (fun hc => hn ⟨ha,hb,hc⟩)]
    linarith only [h₀,h₁,h₃,toll_bad h.2.1 hb]
  linarith only [h₀,h₂,h₃,toll_bad h.1 ha]

theorem good_mass (h : (Piece.face a b c α β γ).Shape)
    (hh : bond a b ∧ bond b c ∧ bond c a) :
    (Piece.face a b c α β γ).mass = 18 * strain (a,b,c) := by
  rw [Piece.face_mass h.2.2.2.2.2.1,good_toll hh.1,good_toll hh.2.1,good_toll hh.2.2]
  simp only [strain]
  ring

theorem tint_norm (h : (Piece.face a b c α β γ).Shape) : ‖tint a b c‖ ≤ 1 := by
  unfold tint
  split
  · rw [← phase_vec,Flux.phase_unit (x:=vec a b) (by rw [vec,← len_complex]; exact h.1)]
  rw [norm_zero]
  exact zero_le_one

/-- Sum of the three pointwise covector residuals, priced locally.
The estimate includes every active triangle and does not require a
separate estimate on the number of bad ones. -/
theorem face_fit (h : (Piece.face a b c α β γ).Shape) (hs : Loose X) (hd : Delaunay X a b c) :
    let f := fun x y => edgeFlux X x y - refEdge (tint a b c) x y
    ‖f a b‖ + ‖f b c‖ + ‖f c a‖ ≤ 1000*(Piece.face a b c α β γ).cost := by
  have hp := Piece.mass_nonneg h
  have ht : (Piece.face a b c α β γ).turns = 1 := by
    simp [Piece.turns,Piece.tally,h.2.2.2.2.2.1]
  rw [Piece.cost,ht,Real.sqrt_one,one_mul]
  by_cases hh : bond a b ∧ bond b c ∧ bond c a
  · have hg : GoodTriple X a b c := ⟨hd.first,hd.second,hd.third,hd.ccw,hh⟩
    obtain ⟨h₁,h₂,h₃⟩ := edgeFlux_residual hg
    have hu := Real.sqrt_le_sqrt (show strain (a,b,c) ≤ (Piece.face a b c α β γ).mass by
      rw [good_mass h hh]
      linarith only [strain_nonneg (a,b,c)])
    simp only [refEdge,tint,if_pos hh]
    linarith only [hp,hu,h₁,h₂,h₃,Real.sqrt_nonneg (Piece.face a b c α β γ).mass]
  simp only [refEdge,tint,if_neg hh,zero_mul,sub_zero]
  have h₁ := edgeFlux_edge hs hd.first hd.second
  have h₂ := edgeFlux_edge hs hd.second hd.third
  have h₃ := edgeFlux_edge hs hd.third hd.first
  rw [Dcost] at h₁ h₂ h₃
  linarith only [h₁,h₂,h₃,bad_mass h hh,Real.sqrt_nonneg (Piece.face a b c α β γ).mass,
    Piece.face_mass (a:=a) (b:=b) (c:=c) h.2.2.2.2.2.1]

end PlanarLJ.Cap.Push
