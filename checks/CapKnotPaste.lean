import CapKnotFan
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Knothe
open Smooth Quant Slice
open Body
open scoped ContDiff

variable {E K : Set Pt} {g l : ℝ → ℝ} {a b τ : ℝ} {w : Pt → ℝ}
  {T L R : Pt → Pt} {u v : Pt} {t : ℝ}

namespace Fan

def fixed (F : Index → Pt → Pt) (i : Index) := turn (direction i) (F i)

variable (C : Fan)

def pair (F : Index → Pt → Pt) (s : Bool) :=
  splice (pole s north) (C.second s) (fixed F (s,some false)) (fixed F (s,some true))

def triple (F : Index → Pt → Pt) (s : Bool) :=
  splice (pole s south) (C.first s) (fixed F (s,none)) (C.pair F s)

theorem triple_eq (F : Index → Pt → Pt) (s : Bool) (p : Pt) :
    C.triple F s p = fixed F (s,C.branch s p) p := by
  by_cases h : C.first s < dot (pole s south) p
  · by_cases j : C.second s < dot (pole s north) p <;>
      simp [triple,splice,pair,branch,h,j]
  simp [triple,splice,branch,h]

theorem paste_eq (F : Index → Pt → Pt) :
    C.paste F = splice e₁ C.mid (C.triple F false) (C.triple F true) := by
  funext p
  by_cases h : C.mid < dot e₁ p <;> simp [paste,which,splice,h,triple_eq,fixed]

variable {C} {F : Index → Pt → Pt} (hs : ∀ i p, F i p ∈ sector)

include hs

theorem fixed_sector (s : Bool) (j : Option Bool) (p : Pt) :
    ∃ x ∈ sector, fixed F (s,j) p = pole s (rot (radial j) x) :=
  ⟨_,hs _ _,pole_rot _ _ _⟩

theorem triple_right (C : Fan) (p : Pt) : 0 ≤ dot e₁ (C.triple F true p) := by
  rw [triple_eq]
  obtain ⟨x,hx,he⟩ := fixed_sector hs true (C.branch true p) p
  simp only [he,pole,if_true,dot,e₁,one_mul,zero_mul,add_zero]
  exact radial_pos hx _

theorem triple_left (C : Fan) (p : Pt) : dot e₁ (C.triple F false p) ≤ 0 := by
  rw [triple_eq]
  obtain ⟨x,hx,he⟩ := fixed_sector hs false (C.branch false p) p
  simp only [he,pole,Bool.false_eq_true,if_false,dot,e₁,one_mul,zero_mul,add_zero,
    Prod.fst_neg,neg_nonpos]
  exact radial_pos hx _

theorem pair_right (C : Fan) (s : Bool) (p : Pt) :
    0 ≤ dot (pole s south) (C.pair F s p) := by
  unfold pair splice
  split
  · obtain ⟨x,hx,he⟩ := fixed_sector hs s (some true) p
    rw [he,pole_dot,radial,central_rot]
    exact south_pos hx
  obtain ⟨x,hx,he⟩ := fixed_sector hs s (some false) p
  rw [he,pole_dot,radial]
  exact south_south hx

variable (h : ∀ i, Drives (C.localSet E i) τ (F i))
include h

omit hs in
theorem fixed_drives (i : Index) : Drives (C.part E i) τ (fixed F i) :=
  Drives.turn (direction_unit i) (h i)

theorem pair_drives (s : Bool) : Drives (C.stem E s) τ (C.pair F s) := by
  refine Drives.splice (fixed_drives h (s,some false))
    (fixed_drives h (s,some true)) ?_ ?_
  · intro p
    obtain ⟨x,hx,he⟩ := fixed_sector hs s (some false) p
    rw [he,pole_dot,radial]
    exact north_south hx
  intro p
  obtain ⟨x,hx,he⟩ := fixed_sector hs s (some true) p
  rw [he,pole_dot,radial,central_rot]
  exact north_pos hx

theorem triple_drives (s : Bool) : Drives (C.half E s) τ (C.triple F s) := by
  refine Drives.splice (fixed_drives h (s,none)) (pair_drives hs h s) ?_ (pair_right hs C s)
  intro p
  obtain ⟨x,hx,he⟩ := fixed_sector hs s none p
  rw [he,pole_dot,radial]
  exact south_north hx

/-- A common choice of five cuts works for every collection of six
admissible fields. Each one is evaluated in its own rotated frame. -/
theorem paste_drives : Drives E τ (C.paste F) := by
  rw [paste_eq]
  exact Drives.splice (triple_drives hs h false) (triple_drives hs h true)
    (triple_left hs C) (triple_right hs C)

end Fan

end PlanarLJ.Cap.Knothe
