import CapPushStokes
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Push

open scoped ContDiff
open Smooth

/-- A finite mesh witness is needed only along an eventual tail. -/
structure Mesh.Family (R : ℕ → Mesh) (Y : ℕ → Layer) : Prop where
  well : Mesh.Well R Y
  pointed : ∀ᶠ j in atTop, (R j).Pointed (Y j).X

variable {B : Bulk ℝ} {J : KernelData B} {h : ℕ → ℕ} {e : ℝ}
  {Y : ℕ → Layer} {R : ℕ → Mesh} {z : Pt → Pt} {V : Measure Pt} {p : Pt → ℂ}
  {D : Set Pt} {P : ℝ} {c : Pt → ℝ}

theorem Mesh.Family.subseq (H : Mesh.Family R Y) {u : ℕ → ℕ} (hu : StrictMono u) :
    Mesh.Family (R ∘ u) (Y ∘ u) :=
  ⟨hu.tendsto_atTop.eventually H.well,hu.tendsto_atTop.eventually H.pointed⟩

/-- Convergence of the actual smooth probes is forced by the strong
convergence of the triangle labels. It is independent of the choice
of empty-circle triangulation. -/
theorem Mesh.Family.dual_limit (H : Mesh.Family R Y) (hy : Confined B h Y e)
    (hb : B.correct) (hm : Margin J) (hz : Converges (tags h Y) z)
    {F : Pt → ℂ} (hc : ContDiff ℝ ∞ F) (hk : HasCompactSupport F) :
    Tendsto (fun j => ((R j).draw (Y j).X).pairing (Y j) F)
      atTop (𝓝 (curlDual z F)) := by
  obtain ⟨L,hL⟩ := smooth_lip hc hk
  have hl := (H.well.vector_vanish hy hb hm hL).add (curlDual_tendsto hz hc hk)
  rw [zero_add] at hl
  apply hl.congr'
  filter_upwards [H.well,H.pointed,hy.control] with j hj hp he
  rw [hj.stokes he.2.1 hp (N := h j) he.1 hc hk,tags,sub_add_cancel]

theorem Mesh.Family.tests (H : Mesh.Family R Y) (hy : Confined B h Y e)
    (hb : B.correct) (hm : Margin J) (hz : Converges (tags h Y) z) (hv : IsCurl z V p) :
    Tests (fun j => (R j).draw (Y j).X) Y V p := by
  intro F hc hk
  rw [← hv F hc hk]
  exact H.dual_limit hy hb hm hz hc hk

def Mesh.Family.circulation [IsFiniteMeasure V] (H : Mesh.Family R Y) (hy : Confined B h Y e)
    (hb : B.correct) (hm : Margin J) (hz : Converges (tags h Y) z) (hv : IsCurl z V p)
    (hp : Polar V p) : Circulation J Y V :=
  Push.circulation hy hb hm (H.well.ready hy) hp (H.tests hy hb hm hz hv)

def Mesh.Family.localData [IsFiniteMeasure V] (H : Mesh.Family R Y) (hy : Confined B h Y e)
    (hb : B.correct) (hm : Margin J) (hz : Converges (tags h Y) z) (hv : IsCurl z V p)
    (hp : Polar V p) (hd : MeasurableSet D) (he : Boundary B c Y D P) :
    LocalData J c P (V.real D) :=
  Push.localData hy hb hm (H.well.ready hy) hp (H.tests hy hb hm hz hv) hd he

theorem Mesh.Family.lower [IsFiniteMeasure V] (H : Mesh.Family R Y) (hy : Confined B h Y e)
    (hb : B.correct) (hm : Margin J) (hc : CellLaw B Real.sqrt c) (hz : Converges (tags h Y) z)
    (hv : IsCurl z V p) (hp : Polar V p) (hd : MeasurableSet D) (he : Boundary B c Y D P) :
    P + 9/52*V.real D ≤ e :=
  Push.lower hy hb hm hc (H.well.ready hy) hp (H.tests hy hb hm hz hv) hd he

end PlanarLJ.Cap.Push
