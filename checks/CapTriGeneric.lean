import CapTriPower
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap

namespace Triangulation

open Push Classical
variable {X : Config ℝ} {w : Pt → ℝ} {a b c d : Pt}

private def rich (P : (Pt → ℝ) → Prop) :=
  IsOpen {v | P v} ∧ Dense {v | P v}

private theorem rich_all (L : Config ℝ) (P : Pt → (Pt → ℝ) → Prop)
    (h : ∀ x, rich (P x)) : rich (fun v => ∀ x ∈ L, P x v) := by
  induction L with
  | nil =>
    simp only [rich,List.not_mem_nil,IsEmpty.forall_iff,implies_true,Set.setOf_true]
    exact ⟨isOpen_univ,dense_univ⟩
  | cons a L ih =>
    have he : {v | ∀ x ∈ a :: L, P x v} = {v | P a v} ∩ {v | ∀ x ∈ L, P x v} := by
      ext v
      simp
    unfold rich
    rw [he]
    exact ⟨(h a).1.inter ih.1,(h a).2.inter_of_isOpen_left ih.2 (h a).1⟩

private def eligible (a b c d : Pt) := leftOf a b c ∧ d ≠ a ∧ d ≠ b ∧ d ≠ c

private theorem untied (a b c d : Pt) :
    rich (fun v => eligible a b c d → power v a b c d ≠ 0) := by
  by_cases h : eligible a b c d
  · simp only [rich,h,true_implies]
    refine ⟨isOpen_ne_fun (by unfold power; fun_prop) continuous_const,?_⟩
    apply dense_iff_inter_open.mpr
    rintro U hU ⟨v,hv⟩
    by_cases h₀ : power v a b c d = 0
    · let p : ℝ → Pt → ℝ := fun t x => v x + t * (if x = d then 1 else 0)
      have ht : Tendsto p (𝓝[>] 0) (𝓝 v) := by
        have hh : Continuous p := continuous_pi fun x => by unfold p; fun_prop
        simpa [p] using tendsto_nhdsWithin_of_tendsto_nhds
          (s := Set.Ioi (0:ℝ)) (hh.tendsto 0)
      have h₁ : ∀ᶠ t in 𝓝[>] 0, p t ∈ U := ht (hU.mem_nhds hv)
      have h₂ : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
      obtain ⟨t,hu,hpos⟩ := (h₁.and h₂).exists
      have he : power (p t) a b c d = power v a b c d + turn a b c*t := by
        simp only [power,p,if_neg h.2.1.symm,if_neg h.2.2.1.symm,if_neg h.2.2.2.symm,if_true]
        ring
      exact ⟨p t,hu,ne_of_gt (by rw [he,h₀,zero_add]; exact mul_pos h.1 hpos)⟩
    exact ⟨v,hv,h₀⟩
  simp only [rich,h,false_implies,Set.setOf_true]
  exact ⟨isOpen_univ,dense_univ⟩

private theorem sign_persists {f : (Pt → ℝ) → ℝ} (hf : Continuous f) :
    ∀ᶠ v in 𝓝 (0:Pt → ℝ), (0 < f 0 → 0 < f v) ∧ (0 < f v → 0 ≤ f 0) := by
  rcases lt_trichotomy 0 (f 0) with h|h|h
  · filter_upwards [(hf.tendsto 0).eventually (lt_mem_nhds h)] with v hv
    exact ⟨fun _ => hv,fun _ => h.le⟩
  · exact Eventually.of_forall fun _ => ⟨fun hh => (h.not_lt hh).elim,fun _ => h.le⟩
  filter_upwards [(hf.tendsto 0).eventually (gt_mem_nhds h)] with v hv
  exact ⟨fun hh => (h.not_gt hh).elim,fun hh => (not_lt_of_ge hh.le hv).elim⟩

theorem eventually_list {α : Type*} {p : Pt → α → Prop} {f : Filter α} (L : Config ℝ) :
    (∀ᶠ x in f, ∀ d ∈ L, p d x) ↔ ∀ d ∈ L, ∀ᶠ x in f, p d x :=
  L.finite_toSet.eventually_all

structure Regular (X : Config ℝ) (w : Pt → ℝ) : Prop where
  strict : ∀ a ∈ X, ∀ b ∈ X, ∀ d ∈ X, 0 < gap 0 a b d → 0 < gap w a b d
  weak : ∀ a ∈ X, ∀ b ∈ X, ∀ d ∈ X, 0 < gap w a b d → 0 ≤ gap 0 a b d
  circle : ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, ∀ d ∈ X,
    0 < power w a b c d → 0 ≤ power 0 a b c d
  separate : ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, ∀ d ∈ X,
    leftOf a b c → d ≠ a → d ≠ b → d ≠ c → power w a b c d ≠ 0

/-- A single perturbation resolves all ties, without changing the
ground coordinates or reversing any strict power tests. -/
theorem exists_regular (X : Config ℝ) : ∃ w, Regular X w := by
  have hg : ∀ᶠ v in 𝓝 (0:Pt → ℝ), ∀ a ∈ X, ∀ b ∈ X, ∀ d ∈ X,
      (0 < gap 0 a b d → 0 < gap v a b d) ∧ (0 < gap v a b d → 0 ≤ gap 0 a b d) := by
    apply (eventually_list X).mpr
    intro a _
    apply (eventually_list X).mpr
    intro b _
    apply (eventually_list X).mpr
    intro d _
    exact sign_persists (f := fun v => gap v a b d) (by unfold gap; fun_prop)
  have hp : ∀ᶠ v in 𝓝 (0:Pt → ℝ), ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, ∀ d ∈ X,
      0 < power v a b c d → 0 ≤ power 0 a b c d := by
    apply (eventually_list X).mpr
    intro a _
    apply (eventually_list X).mpr
    intro b _
    apply (eventually_list X).mpr
    intro c _
    apply (eventually_list X).mpr
    intro d _
    exact (sign_persists (f := fun v => power v a b c d) (by unfold power; fun_prop)).mono
      fun _ h => h.2
  have hr := rich_all X _ (fun a => rich_all X _ (fun b =>
    rich_all X _ (fun c => rich_all X _ (untied a b c))))
  obtain ⟨U,hU,ho,hu⟩ := mem_nhds_iff.mp (hg.and hp)
  obtain ⟨v,hv,hm⟩ := hr.2.exists_mem_open ho ⟨_,hu⟩
  obtain ⟨h₁,h₂⟩ := hU hm
  exact ⟨v,fun a ha b hb d hd => (h₁ a ha b hb d hd).1,
    fun a ha b hb d hd => (h₁ a ha b hb d hd).2,h₂,
    fun a ha b hb c hc d hd h h₀ h₁ h₂ => hv a ha b hb c hc d hd ⟨h,h₀,h₁,h₂⟩⟩

end Triangulation

end PlanarLJ.Cap
