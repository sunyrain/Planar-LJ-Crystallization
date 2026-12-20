import CapTraceSupport
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Body
open Smooth

variable {B : Bulk ℝ} {S : Surface ℝ} {c : Pt → ℝ} {x n : Pt}

/-- Euclidean circumradius about the origin, independent of the
sup-norm used by the ambient measure space. -/
def radius (c : Pt → ℝ) :=
  sSup ((fun x => Real.sqrt (norm2 x)) '' {x | wulff c x})

theorem area (hs : S.correct B Real.sqrt) :
    volume.real {x | wulff S.c x} = S.A := (area_is_volume hs).symm

theorem geometry (hs : S.correct B Real.sqrt) :
    IsCompact {x | wulff S.c x} ∧ Convex ℝ {x | wulff S.c x} ∧
    0 < volume.real {x | wulff S.c x} :=
  ⟨compact_wulff _,convex_wulff _,(area hs).symm ▸ hs.2.1⟩

theorem coefficient (hb : B.correct) : B.b = Real.sqrt 3 / 2 := by
  have h₀ := hb.1
  have h₁ := hb.2.1
  have h₂ := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  nlinarith only [h₀,h₁,h₂,Real.sqrt_nonneg 3]

theorem symmetry (hb : B.correct) (hc : CellLaw B Real.sqrt c) (x : Pt) :
    wulff c (spin (Real.sqrt 3 / 2) x) ↔ wulff c x := by
  rw [← coefficient hb]
  exact spinBody realField hb hc x

theorem central (hb : B.correct) (hc : CellLaw B Real.sqrt c) (x : Pt) :
    wulff c (-x) ↔ wulff c x := by
  change wulff c (opp x) ↔ _
  rw [← spinThree hb.2.1,spinBody realField hb hc,spinBody realField hb hc,
    spinBody realField hb hc]

private theorem nonzero_point (hs : S.correct B Real.sqrt) :
    ∃ x, wulff S.c x ∧ x ≠ (0:Pt) := by
  by_contra! h
  have hsub : {x | wulff S.c x} ⊆ {(0:Pt)} := fun x hx => h x hx
  have hm := measureReal_mono (μ := volume) hsub (by rw [measure_singleton]; exact ENNReal.zero_ne_top)
  rw [measureReal_def,measureReal_def,measure_singleton,ENNReal.toReal_zero] at hm
  exact (geometry hs).2.2.not_ge hm

theorem maximal (hs : S.correct B Real.sqrt) :
    ∃ x, wulff S.c x ∧ Real.sqrt (norm2 x) = radius S.c ∧
      ∀ y, wulff S.c y → Real.sqrt (norm2 y) ≤ Real.sqrt (norm2 x) := by
  let f := fun x : Pt => Real.sqrt (norm2 x)
  have hf : Continuous f := by unfold f norm2 dot; fun_prop
  obtain ⟨y,hy,_⟩ := nonzero_point hs
  obtain ⟨x,hx,hh⟩ := (compact_wulff S.c).exists_isMaxOn ⟨y,hy⟩ hf.continuousOn
  have hmax : IsGreatest (f '' {x | wulff S.c x}) (f x) :=
    ⟨⟨x,hx,rfl⟩,by rintro _ ⟨z,hz,rfl⟩; exact hh hz⟩
  exact ⟨x,hx,hmax.csSup_eq.symm,fun _ hz => hh hz⟩

theorem outer (hs : S.correct B Real.sqrt) (hx : wulff S.c x) :
    Real.sqrt (norm2 x) ≤ radius S.c := by
  obtain ⟨_,_,he,hm⟩ := maximal hs
  exact (hm x hx).trans_eq he

theorem radius_pos (hs : S.correct B Real.sqrt) : 0 < radius S.c := by
  obtain ⟨x,hx,hne⟩ := nonzero_point hs
  refine lt_of_lt_of_le (Real.sqrt_pos.mpr ?_) (outer hs hx)
  by_contra! h
  unfold norm2 dot at h
  apply hne
  exact Prod.ext (by change x.1 = 0; nlinarith) (by change x.2 = 0; nlinarith)

theorem radius_cap (hb : B.correct) (hs : S.correct B Real.sqrt) :
    radius S.c < 7179/5000 := by
  obtain ⟨x,hx,he,_⟩ := maximal hs
  exact he.symm.trans_lt (wulff_cap hb hs.1 hx)

theorem price_lower (hb : B.correct) (hs : S.correct B Real.sqrt) (hn : unit n) :
    Real.sqrt 3 / 2 * radius S.c ≤ S.c n := by
  obtain ⟨x,hx,he,_⟩ := maximal hs
  rw [← coefficient hb,← he]
  exact sixfoldInradius realField hb hs.1 hx hn

/-- The whole closed disc is contained, including all possible
contacts at the sharp sixfold inradius. -/
theorem inner (hb : B.correct) (hs : S.correct B Real.sqrt)
    (hx : Real.sqrt (norm2 x) ≤ Real.sqrt 3 / 2 * radius S.c) : wulff S.c x := by
  intro n hn
  have hh := (le_abs_self _).trans (Trace.dot_le x n)
  rw [show norm2 n = 1 from hn,Real.sqrt_one,mul_one] at hh
  exact hh.trans (hx.trans (price_lower hb hs hn))

theorem interior_bound (hb : B.correct) (hs : S.correct B Real.sqrt) : InteriorBound S.c := by
  have hp := radius_pos hs
  refine ⟨Real.sqrt 3 / 2 * radius S.c / 2,by positivity,fun n hn => ?_⟩
  exact le_trans (le_of_eq (by ring)) (price_lower hb hs hn)

end PlanarLJ.Cap.Body
