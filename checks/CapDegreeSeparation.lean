import CapDegree
open PlanarLJ.Model PlanarLJ.Box PlanarLJ.Analysis PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap
namespace Degree

variable {X : Config ℝ} {x y z v w : Pt}

private theorem band (h : bond y x) : d2 y x ∈ Set.Icc (0.96:ℝ) 1.041 := by
  obtain ⟨hl,hu⟩ := h
  constructor <;> linarith only [hl,hu]

theorem first_side (h : GoodTriple X x y z) : d2 y x ∈ Set.Icc (0.96:ℝ) 1.041 := by
  rw [distSymm]
  exact band h.2.2.2.2.1

private theorem angle (h : GoodTriple X x y z) :
    sideTest y z x ∈ Set.Icc (0.43:ℝ) 0.57 := by
  obtain ⟨h₁,h₂⟩ := first_side h
  obtain ⟨h₃,h₄⟩ := band h.2.2.2.2.2.2
  obtain ⟨h₅,h₆⟩ := band h.2.2.2.2.2.1
  constructor <;> linarith only [sideFormula y z x,h₁,h₂,h₃,h₄,h₅,h₆]

private theorem apart (hw : Wide X) (hy : y ∈ X) (hz : z ∈ X) (hn : y ≠ z) :
    (0.67:ℝ) ≤ d2 y z := by
  linarith only [hw y hy z hz hn]

/-- Coordinates of a possible third vertex, using the directed base
and its positive quarter turn as orthogonal axes of equal length. -/
private theorem box (hy : d2 y x ∈ Set.Icc (0.96:ℝ) 1.041)
    (hw : d2 w x ∈ Set.Icc (0.96:ℝ) 1.041) (hd : 0.67 ≤ d2 y w)
    (hs : 0 ≤ turn x y w) (hl : 0.43 ≤ sideTest y w x) :
    sideTest y w x ∈ Set.Icc (0.43:ℝ) 0.71 ∧ turn x y w ∈ Set.Icc (0.63:ℝ) 1.05 := by
  have hu : sideTest y w x ≤ 0.71 := by linarith only [sideFormula y w x,hy.2,hw.2,hd]
  have he : sideTest y w x ^ 2 + turn x y w ^ 2 = d2 y x * d2 w x := by
    simp only [turn,sideTest,cross,d2,norm2,dot,csub]
    ring
  have ha := mul_le_mul hy.1 hw.1 (by norm_num) (by linarith only [hy.1])
  have hb := mul_le_mul hy.2 hw.2 (by linarith only [hw.1]) (by norm_num)
  have hc := pow_le_pow_left₀ (by linarith only [hl]) hu 2
  refine ⟨⟨hl,hu⟩,?_,?_⟩
  · nlinarith only [hs,he,ha,hc]
  nlinarith only [he,hb,sq_nonneg (sideTest y w x)]

private theorem width {l r a b : ℝ} (ha : a ∈ Set.Icc l r) (hb : b ∈ Set.Icc l r) :
    (a-b)^2 ≤ (r-l)^2 := by
  nlinarith only [mul_nonneg (show 0 ≤ r-l-(a-b) by linarith only [ha.2,hb.1])
    (show 0 ≤ r-l+(a-b) by linarith only [ha.1,hb.2])]

/-- A directed good edge admits only one such nearby point on its
left. This also rules out any extra good ray inside the face angle. -/
private theorem single (hw : Wide X) (h : GoodTriple X x y z)
    (hv : v ∈ X) (hn : y ≠ v) (hr : d2 v x ∈ Set.Icc (0.96:ℝ) 1.041)
    (hs : 0 ≤ turn x y v) (hl : 0.43 ≤ sideTest y v x) : z = v := by
  have hy := h.2.1
  have hz := h.2.2.1
  have ht : 0 < turn x y z := h.2.2.2.1
  have hu := first_side h
  obtain ⟨ha,hb⟩ := box hu (band h.2.2.2.2.2.2)
    (apart hw hy hz (leftNeq (leftCyc h.2.2.2.1))) ht.le (angle h).1
  obtain ⟨hc,hd⟩ := box hu hr (apart hw hy hv hn) hs hl
  have he : (sideTest y z x - sideTest y v x)^2 + (turn x y z - turn x y v)^2 =
      d2 y x * d2 z v := by
    simp only [turn,sideTest,cross,d2,norm2,dot,csub]
    ring
  by_contra hne
  have hm := mul_le_mul hu.1 (apart hw hz hv hne) (by norm_num) (by linarith only [hu.1])
  linarith only [he,width ha hc,width hb hd,hm]

theorem extension (hw : Wide X) (h : GoodTriple X x y z) (g : GoodTriple X x y v) :
    z = v :=
  single hw h g.2.2.1 (leftNeq (leftCyc g.2.2.2.1)) (band g.2.2.2.2.2.2)
    (show 0 < turn x y v from g.2.2.2.1).le (angle g).1

private theorem one_side (hw : Wide X) (h : GoodTriple X x y z) (g : GoodTriple X x v w)
    (hn : y ≠ v) (hs : 0 ≤ turn x y v) : sideTest y v x ≤ 0.57 := by
  by_contra! ht
  have he := single hw h g.2.1 hn (first_side g) hs (by linarith only [ht])
  exact ht.not_ge (he ▸ (angle h).2)

/-- Starts of two distinct counterclockwise faces have a definite
angular gap even when their mutual distance is below the bond cutoff. -/
theorem start_gap (hw : Wide X) (h : GoodTriple X x y z) (g : GoodTriple X x v w)
    (hn : y ≠ v) : sideTest y v x ≤ 0.57 := by
  rcases le_total 0 (turn x y v) with hs | hs
  · exact one_side hw h g hn hs
  have hv : 0 ≤ turn x v y := by rw [turnFlip]; exact neg_nonneg.mpr hs
  have he : sideTest y v x = sideTest v y x := by
    simp only [sideTest,dot]
    ring
  exact he.trans_le (one_side hw g h hn.symm hv)

end Degree
end PlanarLJ.Cap
