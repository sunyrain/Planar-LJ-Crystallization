import CapSliceBase
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Slice
open Smooth

variable {K : Set Pt} {x y : ℝ}

theorem project_iff : y ∈ Prod.snd '' K ↔ (fiber K y).Nonempty := by
  constructor
  · rintro ⟨⟨x,y⟩,hx,rfl⟩
    exact ⟨x,hx⟩
  rintro ⟨x,hx⟩
  exact ⟨(x,y),hx,rfl⟩

theorem height_range (hk : IsCompact K) (hx : (x,y) ∈ K) : y ∈ Set.Icc (low K) (high K) := by
  have hp := hk.image continuous_snd
  have hm : y ∈ Prod.snd '' K := ⟨(x,y),hx,rfl⟩
  exact ⟨csInf_le hp.bddBelow hm,le_csSup hp.bddAbove hm⟩

theorem projection (hk : IsCompact K) (hc : Convex ℝ K) (hn : K.Nonempty) :
    Prod.snd '' K = Set.Icc (low K) (high K) := by
  have hp := hk.image continuous_snd
  have hq : Convex ℝ (Prod.snd '' K) := hc.linear_image (LinearMap.snd ℝ ℝ ℝ)
  have he := hn.image Prod.snd
  exact Set.Subset.antisymm
    (fun _ hx => ⟨csInf_le hp.bddBelow hx,le_csSup hp.bddAbove hx⟩)
    (hq.ordConnected.out (hp.sInf_mem he) (hp.sSup_mem he))

theorem fiber_nonempty (hk : IsCompact K) (hc : Convex ℝ K) (hn : K.Nonempty)
    (hy : y ∈ Set.Icc (low K) (high K)) : (fiber K y).Nonempty := by
  rw [← project_iff,projection hk hc hn]
  exact hy

theorem nonempty (ha : 0 < volume.real K) : K.Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty.mp h] at ha
  simp at ha

theorem height_pos (hk : IsCompact K) (ha : 0 < volume.real K) : low K < high K := by
  by_contra! h
  have he : K ⊆ (Set.univ : Set ℝ) ×ˢ {high K} := by
    rintro ⟨x,y⟩ hx
    have hy := height_range hk hx
    exact ⟨Set.mem_univ _,le_antisymm hy.2 (h.trans hy.1)⟩
  have hh : volume ((Set.univ : Set ℝ) ×ˢ {high K}) = 0 := by
    change (volume.prod volume) (_ ×ˢ _) = _
    rw [Measure.prod_prod,measure_singleton,mul_zero]
  rw [measureReal_def,measure_mono_null he hh,ENNReal.toReal_zero] at ha
  exact ha.false

theorem width_outside (hk : IsCompact K) (hy : y ∉ Set.Icc (low K) (high K)) :
    width K y = 0 := by
  have he : fiber K y = ∅ := Set.eq_empty_of_forall_notMem (fun _ hx => hy (height_range hk hx))
  simp [width,he]

/-- Convex combinations of two horizontal slices contain the
corresponding convex combination of their endpoint intervals. -/
theorem width_concave (hk : IsCompact K) (hc : Convex ℝ K) (hn : K.Nonempty) :
    ConcaveOn ℝ (Set.Icc (low K) (high K)) (width K) := by
  refine ⟨convex_Icc _ _,?_⟩
  intro x hx y hy a b ha hb he
  have hx' := fiber_nonempty hk hc hn hx
  have hy' := fiber_nonempty hk hc hn hy
  have h (u v : ℝ) (hu : u ∈ fiber K x) (hv : v ∈ fiber K y) :
      (a*u+b*v,a*x+b*y) ∈ K :=
    hc (show (u,x) ∈ K from hu) (show (v,y) ∈ K from hv) ha hb he
  have hkx := fiber_compact hk x
  have hky := fiber_compact hk y
  have hh := le_width hk hc (h _ _ (hkx.sInf_mem hx') (hky.sInf_mem hy'))
    (h _ _ (hkx.sSup_mem hx') (hky.sSup_mem hy'))
  rw [width_eq hk hc hx',width_eq hk hc hy']
  simp only [smul_eq_mul]
  linarith only [hh]

end PlanarLJ.Cap.Slice
