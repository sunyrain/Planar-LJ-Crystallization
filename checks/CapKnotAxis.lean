import CapKnotDrive
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Knothe
open Smooth Quant Slice
open Body
open scoped ContDiff

variable {E K : Set Pt} {g l : ℝ → ℝ} {a b τ : ℝ} {w : Pt → ℝ}
  {T L R : Pt → Pt} {u v : Pt} {t : ℝ}

/-- The first Boolean chooses the right or left half. Within each half,
the upper sector is cut first and the remaining two are bisected, all
relative to the local frame. -/
abbrev Index := Bool × Option Bool

def north : Pt := (1/2,Real.sqrt 3/2)
def south : Pt := (1/2,-Real.sqrt 3/2)
def pole (s : Bool) (x : Pt) := if s then x else -x

def radial : Option Bool → Pt
  | none => north
  | some false => south
  | some true => e₁

def direction (i : Index) := pole i.1 (radial i.2)

theorem central_unit : unit e₁ := by norm_num [unit,norm2,dot,e₁]

theorem north_unit : unit north := by
  simp only [north,unit,norm2,dot]
  linarith only [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]

theorem south_unit : unit south := by
  simp only [south,unit,norm2,dot]
  linarith only [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]

theorem pole_unit (s : Bool) (hu : unit u) : unit (pole s u) := by
  cases s
  · simpa [pole,unit,norm2,dot] using hu
  exact hu

theorem direction_unit (i : Index) : unit (direction i) := by
  apply pole_unit
  rcases i.2 with _|(_|_)
  · exact north_unit
  · exact south_unit
  exact central_unit

theorem north_rot (x : Pt) : rot north x = advance x := by
  ext <;> simp only [north,advance,rot,spin] <;> ring

theorem south_rot (x : Pt) : rot south x = -advance (advance x) := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  ext <;> simp only [south,advance,rot,spin,Prod.fst_neg,Prod.snd_neg] <;>
    linarith only [congrArg (fun t : ℝ => t*x.1) h,congrArg (fun t : ℝ => t*x.2) h]

theorem central_rot (x : Pt) : rot e₁ x = x := by
  ext <;> simp [rot,e₁]

theorem pole_rot (s : Bool) (u x : Pt) : rot (pole s u) x = pole s (rot u x) := by
  cases s
  · ext <;> simp [rot,pole] <;> ring
  rfl

theorem pole_dot (s : Bool) (u v : Pt) : dot (pole s u) (pole s v) = dot u v := by
  cases s <;> simp [pole,dot]

theorem neg_mem (h : Symmetric K) (x : Pt) : -x ∈ K ↔ x ∈ K := by
  rw [← advance_three]
  exact (h _).trans ((h _).trans (h _))

theorem direction_mem (h : Symmetric K) (i : Index) (x : Pt) :
    rot (direction i) x ∈ K ↔ x ∈ K := by
  rw [direction,pole_rot]
  have he : rot (radial i.2) x ∈ K ↔ x ∈ K := by
    rcases i.2 with _|(_|_)
    · rw [radial,north_rot]
      exact h _
    · rw [radial,south_rot,neg_mem h]
      exact (h _).trans (h _)
    rw [radial,central_rot]
  cases i.1
  · exact (neg_mem h _).trans he
  exact he

theorem first_pos {x : Pt} (hx : x ∈ sector) : 0 ≤ x.1 :=
  (mul_nonneg (Real.sqrt_nonneg 3) (abs_nonneg x.2)).trans hx

theorem radial_pos {x : Pt} (hx : x ∈ sector) (j : Option Bool) :
    0 ≤ (rot (radial j) x).1 := by
  rcases j with _|(_|_)
  · rw [radial,north_rot]
    exact ((mem_sector x).mp hx).1
  · rw [radial,south_rot,Prod.fst_neg]
    exact neg_nonneg.mpr ((mem_sector x).mp hx).2
  rw [radial,central_rot]
  exact first_pos hx

theorem south_pos {x : Pt} (hx : x ∈ sector) : 0 ≤ dot south x := by
  have h := radial_pos hx none
  simp only [dot,north,south,radial,rot] at h ⊢
  linarith only [h]

theorem north_pos {x : Pt} (hx : x ∈ sector) : 0 ≤ dot north x := by
  have h := radial_pos hx (some false)
  simp only [dot,north,south,radial,rot] at h ⊢
  linarith only [h]

theorem south_north {x : Pt} (hx : x ∈ sector) : dot south (rot north x) ≤ 0 := by
  have h := north_pos hx
  simp only [dot,south,north,rot] at h ⊢
  linarith only [h,congrArg (fun t : ℝ => t*x.1)
    (Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num))]

theorem north_south {x : Pt} (hx : x ∈ sector) : dot north (rot south x) ≤ 0 := by
  have h := south_pos hx
  simp only [dot,south,north,rot] at h ⊢
  linarith only [h,congrArg (fun t : ℝ => t*x.1)
    (Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num))]

theorem south_south {x : Pt} (hx : x ∈ sector) : 0 ≤ dot south (rot south x) := by
  simp only [dot,south,rot]
  linarith only [first_pos hx,congrArg (fun t : ℝ => t*x.1)
    (Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num))]

end PlanarLJ.Cap.Knothe
