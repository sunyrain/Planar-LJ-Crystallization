import CapFanFamily
import CapMassLimit
import CapPushBV
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap

open Push Smooth

variable {B : Bulk ℝ} {J : KernelData B} {h : ℕ → ℕ} {Y : ℕ → Layer} {e : ℝ}
  {z : Pt → Pt} {V : Measure Pt} {p : Pt → ℂ}

/-- Total variation of the limit circulation. This bound needs no cell
or exterior comparison, even at the level of scalar inequalities. -/
theorem Confined.curl_bound [IsFiniteMeasure V] (hy : Confined B h Y e) (hb : B.correct)
    (hm : Margin J) (hc : Converges (tags h Y) z) (hp : Polar V p) (hv : IsCurl z V p) :
    9/52*V.real Set.univ ≤ e := by
  obtain ⟨R,H⟩ := hy.family
  let χ : Cut := ⟨fun _ => 1,0,le_rfl,fun _ => ⟨zero_le_one,le_rfl⟩,fun _ _ => by simp⟩
  have he : (∫ x, (χ.f x)^2 ∂V) = V.real Set.univ := by simp [χ]
  by_contra! hn
  let d := (9/52*V.real Set.univ-e)/4
  have hd : 0 < d := by unfold d; linarith only [hn]
  obtain ⟨F,hf,hk,hf₁,hb'⟩ := hp.probe χ (r := V.real Set.univ-d)
    (by rw [he]; exact sub_lt_self _ hd)
  have hu : weightTest χ F = F := by ext; simp [weightTest,χ]
  rw [hu] at hb'
  have ht := (H.tests hy hb hm hc hv).continuous (H.well.ready hy) hy hb hm hp hf hk
  obtain ⟨j,hj,hs,hg,hj'⟩ := ((H.well.ready hy).and (hy.control.and ((hy.energy d hd).and
    (ht.eventually (lt_mem_nhds (sub_lt_self _ hd)))))).exists
  have hh := Drawing.pairing_bound hj hb hm hs.2.1 zero_le_one (fun x _ => hf₁ _)
  unfold d at hg hj' hb'
  linarith only [hn,hg,hj',hb',(le_abs_self _).trans hh]

/-- A single extraction supplies a strong BV limit of the actual labels
with the right area and an identified, finite, priced circulation. -/
theorem Confined.field_limit (hy : Confined B h Y e) (hb : B.correct) (hm : Margin J) :
    ∃ (u : ℕ → ℕ) (z : Pt → Pt) (V : Measure Pt) (p : Pt → ℂ),
      StrictMono u ∧ Converges (tags (h ∘ u) (Y ∘ u)) z ∧
      Smooth.Profile (box B) (2400*(e+1)) z ∧ volumeOf z = B.b ∧
      IsFiniteMeasure V ∧ Polar V p ∧ IsCurl z V p ∧
      9/52*V.real Set.univ ≤ e ∧ Nonempty (Circulation J (Y ∘ u) V) := by
  obtain ⟨R,H⟩ := hy.family
  obtain ⟨u,z,V,p,hu,hc,hs,hV,hp,hv,hj⟩ := H.compact_circulation hy hb hm
  have hm' := H.subseq hu
  exact ⟨u,z,V,p,hu,hc,hs,volume_exact (hy.subseq hu) hb hm hm'.well hm'.pointed hc,
    hV,hp,hv,(hy.subseq hu).curl_bound hb hm hc hp hv,hj⟩

/-- Every further subsequence and every measurable test region are
allowed after extraction. No choice of a limiting energy measure is used. -/
theorem Confined.localized [IsFiniteMeasure V] (hy : Confined B h Y e) (hb : B.correct)
    (hm : Margin J) (hc : Converges (tags h Y) z) (hp : Polar V p) (hv : IsCurl z V p)
    {c : Pt → ℝ} (hs : CellLaw B Real.sqrt c) {D : Set Pt} {P : ℝ}
    (hd : MeasurableSet D) (he : Boundary B c Y D P) : P + 9/52*V.real D ≤ e := by
  obtain ⟨R,H⟩ := hy.family
  exact H.lower hy hb hm hs hc hv hp hd he

end PlanarLJ.Cap
