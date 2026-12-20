import CapProfiles
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap
variable {B : Bulk ℝ} {S : Surface ℝ} {F : ℕ → ℝ} {h : ℕ → ℕ}
  {Y : ℕ → Layer} {e : ℝ} {J : KernelData B}

/-- Input to the field argument, expressed entirely on separated
layers. The number of sites may differ by a bounded amount from h j. -/
structure Confined (B : Bulk ℝ) (h : ℕ → ℕ) (Y : ℕ → Layer) (e : ℝ) : Prop where
  grows : Increasing h
  control : ∀ᶠ j in atTop,
    (Y j).ε = 1/√(h j:ℝ) ∧ Loose (Y j).X ∧
    (Y j).X.length ≤ h j ∧ (h j:ℝ) ≤ ((Y j).X.length:ℝ) + editsLimit B ∧
    ∀ z ∈ (Y j).X, dist ((Y j).point z) origin ≤ capC B + editsLimit B
  energy : ∀ δ : ℝ, 0 < δ → ∀ᶠ j in atTop, (Y j).ε * delta B (Y j).X ≤ e + δ

theorem confined_exists (hb : B.correct) (K : Comparison B Real.sqrt)
    (hm : ∀ n, minimum B n (F n)) {X : ℕ → Config ℝ}
    (hx : GroundSequence B F X) (hi : Increasing h)
    (he : limit (fun j => excess B Real.sqrt F (h j)) e) :
    ∃ Y : ℕ → Layer, Prepared B X h Y ∧ Confined B h Y e := by
  obtain ⟨Y,hp,hctrl⟩ := prepare_sequence hb K hm hx hi
  refine ⟨Y,hp,hi,?_,(prepared_bounds hx hi he hp).2.2⟩
  filter_upwards [hp,hctrl] with j hp' hj
  obtain ⟨hs,⟨n,hed,hn⟩,hr⟩ := hj
  obtain ⟨h₁,h₂,_⟩ := editsBound hed
  rw [(hx _).1.2] at h₁ h₂
  exact ⟨hp'.1,hs,h₁,le_trans (by exact_mod_cast h₂ :
    (h j:ℝ) ≤ ((Y j).X.length:ℝ) + n) (add_le_add le_rfl hn),hr⟩

theorem Confined.mesh (H : Confined B h Y e) :
    Tendsto (fun j => (Y j).ε) atTop (𝓝 0) :=
  (mesh_limit H.grows).congr' (H.control.mono fun _ h => h.1.symm)

/-- The graph assignment can be tested before any limiting measure is
chosen. The transfer error is uniform in the choice of the edge sets. -/
theorem Confined.assigned (H : Confined B h Y e) (hb : B.correct) (hm : Margin J)
    (χ : Cut) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ j in atTop, ∀ E, Extends (Y j).X E →
      (Y j).ε * act (Y j) χ (graphPay (Y j).X E) ≤ (Y j).rest J χ + δ := by
  have ht := H.mesh.const_mul (3/16*χ.L*(e+1))
  rw [mul_zero] at ht
  filter_upwards [H.control,H.energy 1 zero_lt_one,ht.eventually (gt_mem_nhds hd)]
    with j hj hc he
  intro E hE
  apply (graph_floor hb hm hj.2.1 hE χ).trans
  refine add_le_add le_rfl ?_
  have hl := mul_le_mul_of_nonneg_left hc (show 0 ≤ 3/16*χ.L*(Y j).ε from
    mul_nonneg (mul_nonneg (by norm_num) χ.nonneg) (Y j).pos.le)
  linarith only [hl,he]

/-- This is the remaining geometric construction. It asks for the
local boundary and circulation tests, exterior comparison and equality
rigidity. No information about unedited ground states is required. -/
def LayerEstimate (J : KernelData B) (S : Surface ℝ) : Prop :=
  ∀ h Y e, Confined B h Y e → 0 ≤ e → e ≤ leading B Real.sqrt S →
    ∃ g P T, Increasing g ∧ ∃ W : LocalData J S.c P T, W.Y = (fun j => Y (g j)) ∧
      leading B Real.sqrt S ≤ P + circumRadius S.c*T/12 ∧
      (T = 0 → P = leading B Real.sqrt S → ∃ (p : ℕ → Pt) (u : Pt), unit u ∧
        Tendsto (fun j => L1Error (h (g j)) (p j) (Y (g j)).X
          (crystal B Real.sqrt S.c S.A u) u) atTop (𝓝 0))

def LayerEstimate.limits (H : LayerEstimate J S) (hb : B.correct)
    (hs : S.correct B Real.sqrt) (hm : ∀ k, minimum B k (F k)) : Limits B S F where
  Z := {q : ℝ × ℝ // leading B Real.sqrt S ≤ q.1 + circumRadius S.c*q.2/12}
  P z := z.val.1
  T z := z.val.2
  single z := z.val.2 = 0 ∧ z.val.1 = leading B Real.sqrt S
  geometry z := z.property
  equality _ ht hp := ⟨ht,hp⟩
  extract := by
    intro X hx h hi e he h₀ _ hup
    let K := J.comparison hb
    obtain ⟨Y,hp,hc⟩ := confined_exists hb K hm hx hi he
    obtain ⟨g,P,T,hg,W,hw,hgeom,hrig⟩ := H h Y e hc h₀ hup
    have hf := increaseComp hi hg
    have hh : Prepared B X (fun j => h (g j)) (fun j => Y (g j)) := by
      have ht : Tendsto g atTop atTop := tendsto_atTop_mono (grows hg) tendsto_id
      exact ht.eventually hp
    have hw' : Prepared B X (fun j => h (g j)) W.Y := by rw [hw]; exact hh
    obtain ⟨ht,hl⟩ := trace_floor hb hs hx hf (along he hg) W hw'
    refine ⟨g,⟨(P,T),hgeom⟩,hg,ht,?_,?_⟩
    · change P + T/6 ≤ e
      linarith only [ht,hl]
    intro hc'
    obtain ⟨p,u,hu,ha⟩ := hrig hc'.1 hc'.2
    exact ⟨p,u,hu,joint_of_edits hb K hm hs hx hf hh hu ha⟩

end PlanarLJ.Cap
