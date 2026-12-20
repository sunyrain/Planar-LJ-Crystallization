import CapPushSmooth
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Push

variable {B : Bulk ℝ} {J : KernelData B} {h : ℕ → ℕ} {e : ℝ}
  {Y : ℕ → Layer} {R : ℕ → Drawing} {V : Measure Pt} [IsFiniteMeasure V] {p : Pt → ℂ}
  {D : Set Pt} {P : ℝ} {c : Pt → ℝ}

/-- Build the measured current from a finite incidence decomposition,
its local edge prices, and an identification on smooth tests. -/
def circulation (hy : Confined B h Y e) (hb : B.correct) (hm : Margin J)
    (H : Ready R Y) (hp : Polar V p) (hw : Tests R Y V p) : Circulation J Y V where
  m j := (R j).siteMass (Y j)
  j n := (R n).siteCurrent (Y n)
  price := H.mono fun _ hj _ _ => Drawing.site_price hj _
  assigned := H.assigned hy hb hm
  probe := by
    intro χ r hr
    obtain ⟨F,hc,hk,hu,hr'⟩ := hp.probe χ hr
    refine ⟨xy ∘ F,_,?_,?_,hr',?_⟩
    · exact (Complex.continuous_re.comp hc).prodMk (Complex.continuous_im.comp hc)
    · intro z
      rw [Function.comp_apply,norm_xy]
      exact (pow_le_pow_left₀ (norm_nonneg _) (hu _) 2).trans_eq (one_pow 2)
    have ht := hw.continuous H hy hb hm hp (weight_continuous χ hc) (weight_compact χ hk)
    exact ht.congr' (H.mono fun _ hj => (Drawing.current_eq hj χ F).symm)

/-- The interior term is fixed by restriction of the proposed
variation measure to the given measurable region. -/
def localData (hy : Confined B h Y e) (hb : B.correct) (hm : Margin J)
    (H : Ready R Y) (hp : Polar V p) (hw : Tests R Y V p)
    (hd : MeasurableSet D) (he : Boundary B c Y D P) :
    LocalData J c P (V.real D) where
  Y := Y
  D := D
  measurable := hd
  V := V
  finite := inferInstance
  variation := rfl
  exterior := he
  interior := circulation hy hb hm H hp hw

theorem cubic_vanish (hy : Confined B h Y e) :
    Tendsto (fun j => (Y j).ε^3 * ((Y j).X.length:ℝ)) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hy.mesh
  · filter_upwards with j
    exact mul_nonneg (pow_nonneg (Y j).pos.le _) (by positivity)
  filter_upwards [layer_scale hy] with j hj
  rw [show (Y j).ε^3 = (Y j).ε*(Y j).ε^2 by ring,mul_assoc]
  exact mul_le_of_le_one_right (Y j).pos.le hj

/-- Direct local lower bound, with no assumption on convergence of
the signed atomic energies or their total variation. -/
theorem lower (hy : Confined B h Y e) (hb : B.correct) (hm : Margin J)
    (hc : CellLaw B Real.sqrt c) (H : Ready R Y) (hp : Polar V p) (hw : Tests R Y V p)
    (hd : MeasurableSet D) (he : Boundary B c Y D P) :
    P + 9/52*V.real D ≤ e := by
  exact (local_floor hb hc (localData hy hb hm H hp hw hd he) hy.mesh (cubic_vanish hy) hy.energy).2

end PlanarLJ.Cap.Push
