import CapKnotPaste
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
variable (C : Fan)

/-- A finite selection lemma that avoids imposing any measurable
structure on the sector indices. -/
theorem select {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {z : α → Pt} {f : Index → α → β} (hz : Measurable z)
    (hf : ∀ i, Measurable (f i)) : Measurable (fun x => f (C.which (z x)) x) := by
  have hm (s : Bool) : Measurable (fun x => f (s,C.branch s (z x)) x) := by
    have he : (fun x => f (s,C.branch s (z x)) x) =
        fun x => if C.first s < dot (pole s south) (z x) then
          if C.second s < dot (pole s north) (z x) then f (s,some true) x
          else f (s,some false) x
        else f (s,none) x := by
      funext x
      by_cases h : C.first s < dot (pole s south) (z x)
      · by_cases j : C.second s < dot (pole s north) (z x) <;> simp [branch,h,j]
      simp [branch,h]
    rw [he]
    exact Measurable.ite (hz (above_meas _ _))
      (Measurable.ite (hz (above_meas _ _)) (hf _) (hf _)) (hf _)
  have he : (fun x => f (C.which (z x)) x) = fun x =>
      if C.mid < dot e₁ (z x) then f (true,C.branch true (z x)) x
      else f (false,C.branch false (z x)) x := by
    funext x
    by_cases h : C.mid < dot e₁ (z x) <;> simp [which,h]
  rw [he]
  exact Measurable.ite (hz (above_meas _ _)) (hm true) (hm false)

theorem direction_measurable : Measurable (fun p => direction (C.which p)) :=
  C.select (f:=fun i _ => direction i) measurable_id (fun _ => measurable_const)

theorem field_sub (E : Set Pt) (D D' : Pt → Pt) (p : Pt) :
    norm2 (C.field E D p - C.field E D' p) =
      norm2 (D (C.ranks E p) - D' (C.ranks E p)) :=
  Rim.rot_d2 (direction_unit (C.which p)) _ _

theorem field_mem (hs : Symmetric K) {E : Set Pt} {D : Pt → Pt} {p : Pt} :
    C.field E D p ∈ K ↔ D (C.ranks E p) ∈ K :=
  direction_mem hs _ _

theorem field_parametric {α : Type*} [MeasurableSpace α] {z : α → Pt}
    {D : α → Pt → Pt} (hz : Measurable z)
    (hd : Measurable (fun x => D x (C.ranks E (z x)))) :
    Measurable (fun x => C.field E (D x) (z x)) := by
  let F : Index → α → Pt := fun i x => rot (direction i) (D x (C.ranks E (z x)))
  exact C.select (f:=F) hz (fun i => (rot_continuous (direction i)).measurable.comp hd)

namespace Equal
variable {C} (h : C.Equal E)
include h

theorem ranks_mem (p : Pt) :
    (C.ranks E p).1 ∈ Set.Icc (0:ℝ) 1 ∧ (C.ranks E p).2 ∈ Set.Icc (0:ℝ) 1 :=
  (h.source _).rank_mem _

theorem measurable : Measurable (C.ranks E) :=
  C.select (f:=fun i p => rank (C.localSet E i) (Rim.axes (direction i) p))
    measurable_id (fun i => (h.source i).rank_measurable.comp (axes_cont _).measurable)

theorem field_joint {α : Type*} [MeasurableSpace α] {D : α → Pt → Pt}
    (hd : Measurable (Function.uncurry D)) :
    Measurable (Function.uncurry (fun x => C.field E (D x))) :=
  C.field_parametric (D:=fun z : α × Pt => D z.1) measurable_snd
    (hd.comp (measurable_fst.prodMk (h.measurable.comp measurable_snd)))

theorem field_measurable {D : Pt → Pt} (hd : Measurable D) :
    Measurable (C.field E D) :=
  C.field_parametric (D:=fun _ => D) measurable_id (hd.comp h.measurable)

end Equal
end Fan

end PlanarLJ.Cap.Knothe
