import CapPushCanonical
import CapStokes
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap

open scoped ContDiff
open Push Smooth

variable {K : Set Pt} {C : ℝ} {z : Pt → Pt}

/-- A bounded distributional derivative gives a finite polar measure
for the actual complex circulation. Integrability comes directly from
strong convergence of the two scalar tags. -/
theorem Smooth.Profile.polar (H : Profile K C z) (hz : Integrable z) :
    ∃ (V : Measure Pt) (p : Pt → ℂ), IsFiniteMeasure V ∧ Polar V p ∧ IsCurl z V p := by
  obtain ⟨μ,hμ,⟨G⟩⟩ := Chain.gradient H hz
  obtain ⟨hV,p,hp,hc⟩ := G.polar H hz
  exact ⟨G.variation,p,hV,hp,hc⟩

variable {B : Bulk ℝ} {J : KernelData B} {h : ℕ → ℕ} {e : ℝ}
  {Y : ℕ → Layer} {R : ℕ → Mesh}

theorem Confined.subseq (H : Confined B h Y e) {u : ℕ → ℕ} (hu : StrictMono u) :
    Confined B (h ∘ u) (Y ∘ u) e :=
  ⟨increaseComp (f := h) (g := u) H.grows (fun _ => hu (Nat.lt_succ_self _)),hu.tendsto_atTop.eventually H.control,
    fun δ hd => hu.tendsto_atTop.eventually (H.energy δ hd)⟩

/-- Simultaneous strong compactness, BV control, polar decomposition
and original interior charge construction along a single subsequence.
No limiting object is fixed in advance. -/
theorem Push.Mesh.Family.compact_circulation (H : Mesh.Family R Y)
    (hy : Confined B h Y e) (hb : B.correct) (hm : Margin J) :
    ∃ (u : ℕ → ℕ) (w : Pt → Pt) (V : Measure Pt) (p : Pt → ℂ),
      StrictMono u ∧ Converges (tags h Y ∘ u) w ∧ Profile (box B) (2400*(e+1)) w ∧
      IsFiniteMeasure V ∧ Polar V p ∧ IsCurl w V p ∧ Nonempty (Circulation J (Y ∘ u) V) := by
  obtain ⟨u,w,hu,hc,hz⟩ := H.compact_tags hy hb hm
  obtain ⟨V,p,hV,hp,hv⟩ := hz.polar hc.regular
  exact ⟨u,w,V,p,hu,hc,hz,hV,hp,hv,
    ⟨(H.subseq hu).circulation (hy.subseq hu) hb hm hc hv hp⟩⟩

end PlanarLJ.Cap
