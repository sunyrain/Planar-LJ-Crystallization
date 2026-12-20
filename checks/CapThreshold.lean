import CapWindows
import CapInterior
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap

variable {B : Bulk ℝ}
/-- Exterior costs can be approached by disjoint tests avoiding any
fixed compact subset of the density-one region D. -/
def Boundary (B : Bulk ℝ) (c : Pt → ℝ) (Y : ℕ → Layer) (D : Set Pt) (P : ℝ) : Prop :=
  ∀ A ⊆ D, IsCompact A → ∀ δ : ℝ, 0 < δ →
    ∃ n, ∃ w : Fin n → Window, Apart w ∧ (∀ i, Fits B Y (w i)) ∧
      (∀ i, ∀ x ∈ A, (w i).mask.f x = 0) ∧
      P ≤ (∑ i, ((w i).r * c (w i).ν - (w i).slack)) + δ

/-- Local hypotheses for the scalar lower bound. No limit of the
signed energy measures, convergence of total mass, or density estimate
for the incomplete stars is required here. -/
structure LocalData (J : KernelData B) (c : Pt → ℝ) (P T : ℝ) where
  Y : ℕ → Layer
  D : Set Pt
  measurable : MeasurableSet D
  V : Measure Pt
  finite : IsFiniteMeasure V
  variation : T = V.real D
  exterior : Boundary B c Y D P
  interior : Circulation J Y V

variable {J : KernelData B} {c : Pt → ℝ} {e P T : ℝ}

theorem compact_part (V : Measure Pt) [IsFiniteMeasure V] {D : Set Pt}
    (hd : MeasurableSet D) {δ : ℝ} (hδ : 0 < δ) :
    ∃ A ⊆ D, IsCompact A ∧ V.real D ≤ V.real A + δ := by
  obtain ⟨A,ha,hk,hl⟩ := hd.exists_isCompact_lt_add (measure_ne_top V D)
    (ENNReal.ofReal_pos.mpr hδ).ne'
  have hh := (ENNReal.toReal_lt_toReal (measure_ne_top _ _)
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,ENNReal.ofReal_ne_top⟩)).mpr hl
  rw [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hδ.le] at hh
  exact ⟨A,ha,hk,hh.le⟩

theorem row_vanish (hb : B.correct) {Y : ℕ → Layer}
    (scale : Tendsto (fun j => (Y j).ε^3 * ((Y j).X.length:ℝ)) atTop (𝓝 0))
    (χ : Cut) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ j in atTop, -δ ≤ (Y j).row J χ := by
  have ht := scale.const_mul (192 * J.decay * χ.L^2)
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds hd)] with j hj
  exact le_trans (by linarith only [hj]) ((Y j).row_floor J hb χ)

private theorem joint_floor (hb : B.correct) (hc : CellLaw B Real.sqrt c)
    (J : KernelData B) {Y : ℕ → Layer} (hv : Tendsto (fun j => (Y j).ε) atTop (𝓝 0)) {n : ℕ} {w : Fin n → Window}
    (hw : ∀ i, Fits B Y (w i)) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ j in atTop, (∑ i, ((w i).r*c (w i).ν - (w i).slack)) ≤
      (∑ i, (Y j).testEnergy B (w i).weight) + δ := by
  let a := δ/(n+1:ℝ)
  have ha : 0 < a := by unfold a; positivity
  have hall : ∀ᶠ j in atTop, ∀ i, (w i).r*c (w i).ν - (w i).slack ≤
      (Y j).testEnergy B (w i).weight + a :=
    eventually_all.mpr (fun i =>
      window_floor hb (J.comparison hb) hc hv (hw i) ha)
  filter_upwards [hall] with j hj
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hj i)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  have heq : a * (n+1:ℝ) = δ := div_mul_cancel₀ _ (by positivity)
  linarith only [hh,heq,ha]

/-- Freeze a single compact test set. Exterior prices and any cost
controlled by the complementary row can be added without overlap. -/
theorem Boundary.balance {Y : ℕ → Layer} {A D : Set Pt} (h : Boundary B c Y D P)
    (hb : B.correct) (hc : CellLaw B Real.sqrt c)
    (vanish : Tendsto (fun j => (Y j).ε) atTop (𝓝 0))
    (scale : Tendsto (fun j => (Y j).ε^3 * ((Y j).X.length:ℝ)) atTop (𝓝 0))
    (total : ∀ δ : ℝ, 0 < δ → ∀ᶠ j in atTop, (Y j).ε * delta B (Y j).X ≤ e + δ)
    (ha : A ⊆ D) (hk : IsCompact A)
    (cost : ∀ χ : Cut, (∀ x ∈ A, χ.f x = 1) → ∀ δ : ℝ, 0 < δ →
      ∀ᶠ j in atTop, T ≤ (Y j).rest J χ + δ) :
    P + T ≤ e := by
  by_contra! hn
  let δ := (P + T - e)/6
  have hd : 0 < δ := by unfold δ; linarith
  obtain ⟨n,w,ho,hw,h0,hP⟩ := h A ha hk δ hd
  have he : ∀ x ∈ A, (outside ho).f x = 1 := by
    intro x hx
    simp [outside,fun i => h0 i x hx]
  obtain ⟨j,hout,hin,hr,ht⟩ := ((joint_floor hb hc J vanish hw hd).and
    ((cost (outside ho) he δ hd).and
    ((row_vanish (J := J) hb scale (outside ho) hd).and (total δ hd)))).exists
  have eq := split_windows J (Y j) ho
  unfold δ at hP hout hin hr ht hd
  linarith only [hd,hP,hout,hin,hr,ht,eq]

/-- Select the compact part first, then freeze a finite window family.
The cutoff constant may depend arbitrarily on that family. -/
theorem local_floor (hb : B.correct) (hc : CellLaw B Real.sqrt c)
    (H : LocalData J c P T)
    (vanish : Tendsto (fun j => (H.Y j).ε) atTop (𝓝 0))
    (scale : Tendsto (fun j => (H.Y j).ε^3 * ((H.Y j).X.length:ℝ)) atTop (𝓝 0))
    (total : ∀ δ : ℝ, 0 < δ → ∀ᶠ j in atTop, (H.Y j).ε * delta B (H.Y j).X ≤ e + δ) :
    0 ≤ T ∧ P + 9/52*T ≤ e := by
  haveI := H.finite
  refine ⟨H.variation.symm ▸ measureReal_nonneg,?_⟩
  by_contra! h
  let δ := (P + 9/52*T - e)/6
  have hd : 0 < δ := by unfold δ; linarith
  obtain ⟨A,ha,hk,hv⟩ := compact_part H.V H.measurable hd
  have he := H.exterior.balance hb hc vanish scale total ha hk (circulation_floor H.interior hk)
  unfold δ at hv hd
  linarith only [hd,H.variation,hv,he]

end PlanarLJ.Cap
