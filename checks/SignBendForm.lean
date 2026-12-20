import SignChart
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

namespace Interpolation


namespace Bend

open Laplace

/-- On a short interval all terms share the same displacement from the
midpoint. Keeping it symbolic through the products preserves cancellation
of the first-order terms in the curvature test. -/
structure Form where
  mid : BallR
  slope : BallR

namespace Form

def Holds (a : Form) (u x : ℝ) :=
  ∃ v w : ℝ, a.mid.Holds v ∧ a.slope.Holds w ∧ x = v + u*w

def eval (a : Form) (h : BallR) := a.mid.add (h.mul a.slope)
def add (a b : Form) : Form := ⟨a.mid.add b.mid,a.slope.add b.slope⟩
def sub (a b : Form) : Form := ⟨a.mid.sub b.mid,a.slope.sub b.slope⟩
def scale (t : BallR) (a : Form) : Form := ⟨t.mul a.mid,t.mul a.slope⟩
def mul (a b : Form) (h : BallR) : Form :=
  ⟨a.mid.mul b.mid,(a.mid.mul b.slope).add (a.slope.mul (b.eval h))⟩

variable {a b : Form} {u x y : ℝ} {h : BallR}

theorem Holds.eval (ha : a.Holds u x) (hu : h.Holds u) : (a.eval h).Holds x := by
  obtain ⟨v,w,hv,hw,rfl⟩ := ha
  exact hv.add (hu.mul hw)

theorem Holds.add (ha : a.Holds u x) (hb : b.Holds u y) : (a.add b).Holds u (x+y) := by
  obtain ⟨v,w,hv,hw,rfl⟩ := ha
  obtain ⟨s,t,hs,ht,rfl⟩ := hb
  exact ⟨_,_,hv.add hs,hw.add ht,by ring⟩

theorem Holds.sub (ha : a.Holds u x) (hb : b.Holds u y) : (a.sub b).Holds u (x-y) := by
  obtain ⟨v,w,hv,hw,rfl⟩ := ha
  obtain ⟨s,t,hs,ht,rfl⟩ := hb
  exact ⟨_,_,hv.sub hs,hw.sub ht,by ring⟩

theorem Holds.scale (ha : a.Holds u x) (hy : h.Holds y) : (a.scale h).Holds u (y*x) := by
  obtain ⟨v,w,hv,hw,rfl⟩ := ha
  exact ⟨_,_,hy.mul hv,hy.mul hw,by ring⟩

theorem Holds.mul (ha : a.Holds u x) (hb : b.Holds u y) (hu : h.Holds u) :
    (a.mul b h).Holds u (x*y) := by
  have he := hb.eval hu
  obtain ⟨v,w,hv,hw,rfl⟩ := ha
  obtain ⟨s,t,hs,ht,rfl⟩ := hb
  exact ⟨_,_,hv.mul hs,(hv.mul ht).add (hw.mul he),by ring⟩

theorem Holds.widen (ha : a.Holds u x) {t : ℕ} (hy : |y-x| * BallR.scale ≤ t) :
    (Form.mk (a.mid.widen t) a.slope).Holds u y := by
  obtain ⟨v,w,hv,hw,rfl⟩ := ha
  refine ⟨y-u*w,w,hv.expand ?_,hw,by ring⟩
  rwa [show y-u*w-v = y-(v+u*w) by ring]

theorem mean {f g : ℝ → ℝ} {s m : ℝ}
    (hf : ∀ x ∈ Set.uIcc m s, HasDerivAt f (g x) x)
    (hm : a.mid.Holds (f m)) (hg : ∀ x ∈ Set.uIcc m s, a.slope.Holds (g x)) :
    a.Holds (s-m) (f s) := by
  have aux : ∀ {l r : ℝ}, l < r → Set.Icc l r = Set.uIcc m s →
      ∃ t ∈ Set.uIcc m s, f r-f l = (r-l)*g t := by
    intro l r hlr hh
    obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope f g hlr
      (fun x hx => (hf x (hh ▸ hx)).continuousAt.continuousWithinAt)
      (fun x hx => hf x (hh ▸ Set.Ioo_subset_Icc_self hx))
    exact ⟨t,hh ▸ Set.Ioo_subset_Icc_self ht,
      by rw [mul_comm,he,div_mul_cancel₀ _ (sub_ne_zero.mpr hlr.ne')]⟩
  rcases lt_trichotomy m s with h|h|h
  · obtain ⟨t,ht,he⟩ := aux h (Set.uIcc_of_le h.le).symm
    exact ⟨_,_,hm,hg t ht,by linarith⟩
  · subst s
    exact ⟨_,_,hm,hg m Set.left_mem_uIcc,by ring⟩
  obtain ⟨t,ht,he⟩ := aux h (Set.uIcc_of_ge h.le).symm
  exact ⟨_,_,hm,hg t ht,by linarith⟩

end Form

end Bend

end Interpolation

end PlanarLJ.Spectral
