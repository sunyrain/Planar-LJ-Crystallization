import VacantCount
import Recovery
import Mathlib.Order.Interval.Set.Infinite
open PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction
noncomputable section
namespace PlanarLJ.RealCheck

open Set

/-- Coordinates tangent and normal to the long side. The choice of order
makes the orthogonal change of coordinates an involution. -/
def coord (ν : Pt) : Pt →ₗ[ℝ] Pt where
  toFun x := (dot x (perp ν),dot x ν)
  map_add' x y := by ext <;> simp [dot] <;> ring
  map_smul' r x := by ext <;> simp [dot] <;> ring

theorem coord_apply (ν x : Pt) : coord ν x = (dot x (perp ν),dot x ν) := rfl

theorem coord_sq {ν : Pt} (hu : unit ν) : Function.Involutive (coord ν) := by
  intro x
  unfold unit norm2 dot at hu
  apply Prod.ext
  · simp only [coord_apply,dot,perp]
    linarith only [congrArg (fun t : ℝ => t*x.1) hu]
  · simp only [coord_apply,dot,perp]
    linarith only [congrArg (fun t : ℝ => t*x.2) hu]

theorem coord_metric {ν : Pt} (hu : unit ν) (x y : Pt) :
    d2 (coord ν x) (coord ν y) = d2 x y := by
  calc
    _ = norm2 ν * d2 x y := by simp only [coord_apply,dot,perp,d2,norm2,csub]; ring
    _ = _ := by rw [show norm2 ν = 1 from hu,one_mul]

theorem coord_sep {ν : Pt} (hu : unit ν) {X : Config ℝ} {r : ℝ} (h : Sep r X) :
    Sep r (X.map (coord ν)) := by
  refine ⟨h.1.map (coord_sq hu).injective,?_⟩
  intro x hx y hy hne
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hy
  rw [coord_metric hu]
  exact h.2 a ha b hb (fun h' => hne (congrArg (coord ν) h'))

theorem coord_energy {ν : Pt} (hu : unit ν) (B : Bulk ℝ) (X : Config ℝ) :
    energy B (X.map (coord ν)) = energy B X := by
  have h (x y : Pt) : pair B (coord ν x) (coord ν y) = pair B x y := by
    simp only [pair,(coord_sq hu).injective.eq_iff,coord_metric hu]
  simp only [energy,sumMap,h]

/-- Shears arbitrarily close to zero remove ties even for collinear sets. -/
theorem near_generic (X : Config ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t : ℝ, 0 < t ∧ t < δ ∧ Generic X t := by
  let ratio (p : Pt × Pt) := (p.2.1-p.1.1)/(p.1.2-p.2.2)
  have hfin := (X.finite_toSet.prod X.finite_toSet).image ratio
  obtain ⟨t,⟨h₁,h₂⟩,hne⟩ := (Set.Ioo_infinite hδ).exists_notMem_finite hfin
  refine ⟨t,h₁,h₂,?_⟩
  intro a ha b hb h
  unfold sx at h
  by_cases hh : a.2 = b.2
  · exact Prod.ext (by rw [hh] at h; linarith) hh
  apply False.elim
  apply hne
  refine ⟨(a,b),⟨ha,hb⟩,?_⟩
  exact (div_eq_iff (sub_ne_zero.mpr hh)).mpr (by linarith)

/-- Width of a short Gabriel edge in the sheared sweep. -/
theorem sx_width {X : Config ℝ} {a b : Pt} {t : ℝ} (ht : 0 ≤ t)
    (h : Out X t a b) :
    sx t b ≤ sx t a + (131/100)*(1+t) := by
  have hs := h.1.2.1
  simp only [short,d2,norm2,dot,csub] at hs
  have h1 : b.1-a.1 ≤ 131/100 := by nlinarith [sq_nonneg (a.2-b.2)]
  have h2 : b.2-a.2 ≤ 131/100 := by nlinarith [sq_nonneg (a.1-b.1)]
  unfold sx
  linarith only [h1,mul_le_mul_of_nonneg_left h2 ht]

theorem bond_edge {X : Config ℝ} (hs : Sep (855/1000) X)
    {a b : Pt} (ha : a ∈ X) (hb : b ∈ X) (h : bond a b) : Gabriel X a b := by
  refine ⟨?_,by unfold short; linarith [h.2],?_⟩
  · intro he
    subst b
    have hz : d2 a a = 0 := by simp [d2,csub,norm2,dot]
    linarith [h.1]
  intro z hz hza hzb
  linarith only [h.2,hs.2 a ha z hz (Ne.symm hza),hs.2 b hb z hz (Ne.symm hzb)]

end PlanarLJ.RealCheck
