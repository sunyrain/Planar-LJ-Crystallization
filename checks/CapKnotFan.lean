import CapKnotAxis
import CapKnotSplice
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Knothe
open Smooth Quant Slice
open Body
open scoped ContDiff

variable {E K : Set Pt} {g l : ℝ → ℝ} {a b τ : ℝ} {w : Pt → ℝ}
  {T L R : Pt → Pt} {u v : Pt} {t : ℝ}

/-- Each of the five cuts may be translated independently. The two
cuts inside either half need not pass through a common centre. -/
structure Fan where
  mid : ℝ
  first : Bool → ℝ
  second : Bool → ℝ

namespace Fan
variable (C : Fan)

def half (E : Set Pt) (s : Bool) := E ∩ side s e₁ C.mid

def stem (E : Set Pt) (s : Bool) := upper (C.half E s) (pole s south) (C.first s)

def part (E : Set Pt) (i : Index) :=
  match i.2 with
  | none => lower (C.half E i.1) (pole i.1 south) (C.first i.1)
  | some b => C.stem E i.1 ∩ side b (pole i.1 north) (C.second i.1)

def localSet (E : Set Pt) (i : Index) := rot (direction i) ⁻¹' C.part E i

structure Equal (E : Set Pt) : Prop where
  source : ∀ i, Source (C.localSet E i)
  area : ∀ i, volume.real (C.localSet E i) = volume.real E / 6

def branch (s : Bool) (p : Pt) : Option Bool :=
  if C.first s < dot (pole s south) p then some (decide (C.second s < dot (pole s north) p))
  else none

def which (p : Pt) : Index :=
  let s := decide (C.mid < dot e₁ p)
  (s,C.branch s p)

def paste (T : Index → Pt → Pt) (p : Pt) :=
  turn (direction (C.which p)) (T (C.which p)) p

def ranks (E : Set Pt) (p : Pt) :=
  rank (C.localSet E (C.which p)) (Rim.axes (direction (C.which p)) p)

def field (E : Set Pt) (D : Pt → Pt) (p : Pt) :=
  rot (direction (C.which p)) (D (C.ranks E p))

end Fan

theorem Source.fan (hf : Source E) : ∃ C : Fan, C.Equal E := by
  let q := volume.real E / 6
  have hq : 0 < q := div_pos hf.pos (by norm_num)
  have ha : volume.real E = 6*q := by unfold q; ring
  obtain ⟨m,hL,hR,hL',hR'⟩ := hf.cut central_unit (q:=3*q) (by positivity) (by linarith)
  let H := fun s => E ∩ side s e₁ m
  have hh (s : Bool) : Source (H s) ∧ volume.real (H s) = 3*q := by
    cases s
    · exact ⟨hL,hL'⟩
    exact ⟨hR,hR'.trans (by linarith)⟩
  choose a h₁ h₂ h₃ h₄ using fun s => (hh s).1.cut (pole_unit s south_unit) hq
    (by rw [(hh s).2]; linarith)
  have hb (s : Bool) : volume.real (upper (H s) (pole s south) (a s)) = 2*q := by
    rw [h₄,(hh s).2]
    ring
  choose b h₅ h₆ h₇ h₈ using fun s => (h₂ s).cut (pole_unit s north_unit) hq
    (by rw [hb]; linarith)
  let C : Fan := ⟨m,a,b⟩
  have hp (i : Index) : Source (C.part E i) ∧ volume.real (C.part E i) = q := by
    rcases i with ⟨s,_|(_|_)⟩
    · exact ⟨h₁ s,h₃ s⟩
    · exact ⟨h₅ s,h₇ s⟩
    exact ⟨h₆ s,(h₈ s).trans (by rw [hb]; ring)⟩
  refine ⟨C,fun i => rot_source (direction_unit i) (hp i).1,fun i => ?_⟩
  rw [Fan.localSet,measureReal_def,rot_preimage (direction_unit i)]
  exact (hp i).2

end PlanarLJ.Cap.Knothe
