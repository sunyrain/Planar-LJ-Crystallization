import CapSliceSpeed
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Slice
open Smooth

open Body
variable {K : Set Pt} {y s t : ℝ} {p q : Pt}
local notation "k" => Real.sqrt 3

namespace Hex

private theorem slope_order (h : Hex K) (hp : p ∈ K) (hq : q ∈ K)
    (hy : p.2 < y) (hz : y < q.2) :
    (p.1-right K y)/(y-p.2) ≤ (right K y-q.1)/(q.2-y) := by
  have hd : 0 < q.2-p.2 := sub_pos.mpr (hy.trans hz)
  let a := (q.2-y)/(q.2-p.2)
  let b := (y-p.2)/(q.2-p.2)
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hz.le) hd.le
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hy.le) hd.le
  have hh : a+b = 1 := by unfold a b; field_simp; ring
  have hm := h.convex hp hq ha hb hh
  have he : a • p+b • q = (((q.2-y)*p.1+(y-p.2)*q.1)/(q.2-p.2),y) := by
    ext <;> simp only [a,b,Prod.fst_add,Prod.snd_add,Prod.smul_fst,
      Prod.smul_snd,smul_eq_mul] <;> field_simp; ring
  rw [he] at hm
  rw [div_le_div_iff₀ (sub_pos.mpr hy) (sub_pos.mpr hz)]
  linarith only [(div_le_iff₀ hd).mp (h.le_right hm)]

theorem supporting (h : Hex K) (hy : |y| < reach K/2) :
    ∃ r : ℝ, ∀ p ∈ K, p.1+r*p.2 ≤ right K y+r*y := by
  let L := {r : ℝ | ∃ p ∈ K, p.2 < y ∧ r = (p.1-right K y)/(y-p.2)}
  have hne : L.Nonempty := ⟨_,_,h.tip_down,(abs_lt.mp hy).1,rfl⟩
  have hub (q : Pt) (hq : q ∈ K) (hz : y < q.2) :
      (right K y-q.1)/(q.2-y) ∈ upperBounds L := by
    rintro _ ⟨p,hp,hp',rfl⟩
    exact h.slope_order hp hq hp' hz
  have hb : BddAbove L := ⟨_,hub _ h.tip_up (abs_lt.mp hy).2⟩
  refine ⟨sSup L,fun p hp => ?_⟩
  rcases lt_trichotomy p.2 y with h'|h'|h'
  · have hr : (p.1-right K y)/(y-p.2) ≤ sSup L := le_csSup hb ⟨p,hp,h',rfl⟩
    linarith only [(div_le_iff₀ (sub_pos.mpr h')).mp hr]
  · rw [← h']
    exact add_le_add (h.le_right (x:=p.1) (y:=p.2) hp) le_rfl
  have hr := csSup_le hne (hub p hp h')
  linarith only [(le_div_iff₀ (sub_pos.mpr h')).mp hr]

theorem tilt (h : Hex K) (hy : |y| < reach K/2) :
    ∃ r : ℝ, (∀ p ∈ K, p.1+r*p.2 ≤ right K y+r*y) ∧
      Speed.Support (right K y) y (reach K) r ∧
      Speed.Support (right K y) (-y) (reach K) (-r) := by
  obtain ⟨r,hr⟩ := h.supporting hy
  have hp := (h.right_mem hy.le).1
  have h₁ := hr _ (h.advance_mem hp)
  have h₂ := hr _ (h.retreat_mem hp)
  have h₃ := hr _ h.tip_up
  have h₄ := hr _ h.tip_down
  simp only [advance,spin,retreat] at h₁ h₂
  refine ⟨r,hr,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · linarith only [h₁]
  · linarith only [h₃]
  · linarith only [h₂]
  linarith only [h₄]

/-- The plane acts on the entire rotated body. Both signs of the
angular estimate use the same supporting slope. -/
theorem support_tilt (h : Hex K) (hs : s ∈ Set.Ioo (0:ℝ) 1) (t : ℝ) :
    ∃ r : ℝ, (∀ p ∈ moving K t, p.1+r*p.2 ≤ X K s t+r*Y K s t) ∧
      Speed.Support (X K s t) (Y K s t) (reach (moving K t)) r ∧
      Speed.Support (X K s t) (-(Y K s t)) (reach (moving K t)) (-r) :=
  (h.moved t).tilt (h.Y_inside hs t)

end Hex
end PlanarLJ.Cap.Slice
