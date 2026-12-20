import CapPolarRead
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Count.Polar
open Push Real Classical

variable {X : Config ℝ} {a b c n : Pt} {s : Sector} {M : Mesh} {α : ℝ}

def Sweeps (s : Sector) :=
  s.x ≠ s.y ∧ s.x ≠ s.z ∧ 0 < s.α ∧
    (↑(s.α*π) : Real.Angle) = ((Fan.quotient s.x s.y s.z).arg : Real.Angle)

theorem triangle_sweep (h : leftOf a b c) : Sweeps ⟨a,b,c,ratio a b c⟩ := by
  have hb := leftNeq h
  have hc := (leftNeq (leftCyc (leftCyc h))).symm
  have hi : 0 < (Fan.quotient a b c).im := by
    rw [Fan.quotient_im]
    exact div_pos h (Complex.normSq_pos.mpr (Fan.ray_ne hb))
  have h₀ := Complex.arg_nonneg_iff.mpr hi.le
  have he := Fan.ratio_eq hb hc
  rw [abs_of_nonneg h₀] at he
  refine ⟨hb,hc,?_,congrArg _ he⟩
  change 0 < ratio a b c
  apply pos_of_mul_pos_left _ pi_pos.le
  rw [he]
  exact h₀.lt_of_ne (fun hh => hi.ne' (Complex.arg_eq_zero_iff.mp hh.symm).2)


theorem rim_sweep (hb : a ≠ b) (hc : a ≠ c) (ht : ¬leftOf a b c) :
    Sweeps ⟨a,b,c,2-ratio a b c⟩ := by
  have hi : (Fan.quotient a b c).im ≤ 0 := by
    rw [Fan.quotient_im]
    exact div_nonpos_of_nonpos_of_nonneg (le_of_not_gt ht)
      (Complex.normSq_pos.mpr (Fan.ray_ne hb)).le
  refine ⟨hb,hc,show 0 < 2 - ratio a b c by linarith only [(ratio_bounds a b c).2],?_⟩
  change (↑((2-ratio a b c)*π) : Real.Angle) = ((Fan.quotient a b c).arg : Real.Angle)
  rw [sub_mul,Fan.ratio_eq hb hc]
  rcases le_or_gt (Fan.quotient a b c).arg 0 with h|h
  · rw [abs_of_nonpos h,Real.Angle.coe_sub,Real.Angle.coe_two_pi,
      Real.Angle.coe_neg,zero_sub,neg_neg]
  have he : (Fan.quotient a b c).im = 0 := hi.antisymm (Complex.arg_nonneg_iff.mp h.le)
  have hv : (Fan.quotient a b c).re < 0 := by
    by_contra! hh
    exact h.ne' (Complex.arg_eq_zero_iff.mpr ⟨hh,he⟩)
  rw [Complex.arg_eq_pi_iff.mpr ⟨hv,he⟩,abs_of_pos pi_pos,show 2*π-π=π by ring]

theorem sector_sweeps (hm : M.Valid X) (hp : M.Pointed X) (hs : s ∈ M.sectors) :
    Sweeps s := by
  have hb := Fan.mem_darts.mp (hm.fans.first.mem_iff.mp
    (List.mem_map.mpr ⟨s,hs,rfl⟩) : (s.x,s.y) ∈ darts X M.E)
  have hc := Fan.mem_darts.mp (hm.fans.last.mem_iff.mp
    (List.mem_map.mpr ⟨s,hs,rfl⟩) : (s.x,s.z) ∈ darts X M.E)
  obtain ⟨t,ht,hs⟩ := List.mem_flatMap.mp hs
  cases t with
  | triangle a b c =>
    have ht' : Delaunay X a b c := hm.triangles _ ht
    simp [Tile.sectors] at hs
    rcases hs with rfl|rfl|rfl
    · exact triangle_sweep ht'.ccw
    · exact triangle_sweep (leftCyc ht'.ccw)
    exact triangle_sweep (leftCyc (leftCyc ht'.ccw))
  | rim a b c =>
    obtain rfl := List.mem_singleton.mp hs
    exact rim_sweep hb.2.2.1 hc.2.2.1 (hp _ ht c hc.2.1)

theorem sweep_cost (hn : unit n) (hs : Sweeps s) :
    let δ := s.α + angle s.x n s.y / π - angle s.x n s.z / π
    δ = 0 ∧ angle s.x n s.y ≤ angle s.x n s.z ∨ 2 ≤ δ := by
  have he : ((s.α*π - (angle s.x n s.z - angle s.x n s.y) : ℝ) : Real.Angle) = 0 := by
    rw [Real.Angle.coe_sub,arc hn hs.1 hs.2.1,hs.2.2.2,sub_self]
  have h₁ : 0 ≤ angle s.x n s.y := (Fan.reading_bound _ _ _).1
  have h₂ : angle s.x n s.z < 2*π := (Fan.reading_bound _ _ _).2
  have h₃ := mul_pos hs.2.2.1 pi_pos
  dsimp only
  rcases period he (by linarith only [h₁,h₂,h₃]) with h|h
  · left
    exact ⟨by field_simp; linarith only [h],by linarith only [h,h₃]⟩
  right
  field_simp
  linarith only [h]

end PlanarLJ.Cap.Count.Polar
