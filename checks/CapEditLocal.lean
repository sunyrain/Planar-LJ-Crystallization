import CapArea
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap

open Classical

variable {X Y : Config ℝ} {N : ℕ} {p y u : Pt}

private theorem witness_subset
    (hs : ∀ a ∈ X, dist y (relocate Real.sqrt N p a) ≤ 2/√(N:ℝ) → a ∈ Y)
    (h : labelWitness Real.sqrt N p X y u) :
    labelWitness Real.sqrt N p Y y u := by
  obtain ⟨a,ha,b,hb,c,hc,hab,hac,ht,h₁,h₂,h₃,ha',hb',hc',he⟩ := h
  have hg : GoodTriple X a b c := ⟨ha,hb,hc,ht,h₁,h₂,h₃⟩
  have hy : y ∈ openFace N p a b c := ⟨ha',hb',hc'⟩
  exact ⟨a,hs _ ha (openFace_near hg (Or.inl rfl) hy),
    b,hs _ hb (openFace_near hg (Or.inr (Or.inl rfl)) hy),
    c,hs _ hc (openFace_near hg (Or.inr (Or.inr rfl)) hy),
    hab,hac,ht,h₁,h₂,h₃,ha',hb',hc',he⟩

/-- Equality of the full witness predicates makes the chosen labels
identical. This also works for intermediate samples with overlapping faces. -/
theorem label_local (hs : ∀ a, dist y (relocate Real.sqrt N p a) ≤ 2/√(N:ℝ) →
    (a ∈ X ↔ a ∈ Y)) : label Real.sqrt N p X y = label Real.sqrt N p Y y := by
  have he : labelWitness Real.sqrt N p X y = labelWitness Real.sqrt N p Y y := by
    ext v
    exact ⟨witness_subset fun a ha h => (hs a h).mp ha,
      witness_subset fun a ha h => (hs a h).mpr ha⟩
  let chooseLabel (V : Pt → Prop) := if h : ∃ z, V z then Classical.choose h else origin
  exact congrArg chooseLabel he

private theorem unit_bound {a : Pt} (ha : unit a) : ‖asComplex a‖ ≤ 1 := by
  have he : ‖asComplex a‖^2 = 1 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    exact ha
  nlinarith only [he]

private theorem origin_bound : ‖asComplex origin‖ ≤ 1 := by
  change ‖(0:ℂ)‖ ≤ 1
  norm_num

theorem label_bound (N : ℕ) (p : Pt) (X : Config ℝ) (y : Pt) :
    ‖asComplex (label Real.sqrt N p X y)‖ ≤ 1 := by
  unfold label
  split
  · rename_i h
    obtain ⟨a,_,b,_,_,_,_,_,ho,_,_,_,_,_,_,he⟩ := Classical.choose_spec h
    rw [he]
    exact unit_bound (unitSixth (squarePos b a (leftNeq ho).symm))
  exact origin_bound

private theorem error_bound (hu : unit u) (K : Pt → Prop) :
    errorFn N p X K u y ≤ 2 := by
  have hm : ‖asComplex (if K y then phase u else origin)‖ ≤ 1 := by
    split
    · apply unit_bound
      simp only [unit,phase,normRot,show norm2 u = 1 from hu,mul_one]
    exact origin_bound
  rw [errorFn,← complex_dist]
  apply (norm_sub_le _ _).trans
  linarith only [label_bound N p X y,hm]

private def square (N : ℕ) (z : Pt) : Set Pt :=
  let r := 2/√(N:ℝ)
  Set.Icc (z.1-r) (z.1+r) ×ˢ Set.Icc (z.2-r) (z.2+r)

private theorem square_mem {z : Pt} (h : dist y z ≤ 2/√(N:ℝ)) : y ∈ square N z := by
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_le_iff,abs_le,abs_le] at h
  exact ⟨⟨by linarith only [h.1.1],by linarith only [h.1.2]⟩,
    by linarith only [h.2.1],by linarith only [h.2.2]⟩

private theorem square_size (N : ℕ) (z : Pt) : volume.real (square N z) = 16/(N:ℝ) := by
  have hr : 0 ≤ 2/√(N:ℝ) := by positivity
  have ht (x : ℝ) : x-2/√(N:ℝ) ≤ x+2/√(N:ℝ) := by linarith
  unfold Measure.real square
  change ((volume.prod volume) (_ ×ˢ _)).toReal = _
  rw [Measure.prod_prod,ENNReal.toReal_mul,← measureReal_def,← measureReal_def,
    Real.volume_real_Icc_of_le (ht _),Real.volume_real_Icc_of_le (ht _)]
  have he : (2/√(N:ℝ))^2 = 4/(N:ℝ) := by rw [div_pow,Real.sq_sqrt (by positivity)]; norm_num
  calc
    _ = 4 * (2/√(N:ℝ))^2 := by ring
    _ = _ := by rw [he]; ring

/-- A site edit changes any local label test of oscillation at most
two only on a square of area 16/N. -/
theorem single_site_test {a : Pt} (hs : ∀ x, x ≠ a → (x ∈ X ↔ x ∈ Y))
    (N : ℕ) (p : Pt) (f : Config ℝ → Pt → ℝ) (hi : ∀ Z, Integrable (f Z))
    (ho : ∀ y, f X y ≤ f Y y + 2)
    (hl : ∀ y, label Real.sqrt N p X y = label Real.sqrt N p Y y → f X y = f Y y) :
    (∫ y, f X y) ≤ (∫ y, f Y y) + 32 / (N:ℝ) := by
  let z := relocate Real.sqrt N p a
  let E := square N z
  have hE : IsCompact E := isCompact_Icc.prod isCompact_Icc
  have he : Integrable (E.indicator fun _ => (2:ℝ)) volume :=
    (integrable_indicator_iff hE.measurableSet).mpr (integrableOn_const hE.measure_lt_top.ne)
  have hp : f X ≤ f Y + E.indicator (fun _ => (2:ℝ)) := by
    intro x
    rw [Pi.add_apply]
    by_cases hx : x ∈ E
    · rw [Set.indicator_of_mem hx]
      exact ho x
    have hl' : label Real.sqrt N p X x = label Real.sqrt N p Y x := by
      apply label_local
      intro w hw
      apply hs w
      intro hwa
      subst w
      exact hx (square_mem hw)
    rw [Set.indicator_of_notMem hx,add_zero,hl _ hl']
  have hd := integral_mono (hi X) ((hi Y).add he) hp
  simp only [Pi.add_apply] at hd
  rw [integral_add (hi Y) he,integral_indicator_const _ hE.measurableSet,
    smul_eq_mul,show volume.real E = 16/(N:ℝ) from square_size N z] at hd
  exact hd.trans_eq (by ring)

theorem single_site_error {K : Pt → Prop} (hK : IsCompact {x | K x})
    (hv : Convex ℝ {x | K x}) (hu : unit u) {a : Pt}
    (hs : ∀ x, x ≠ a → (x ∈ X ↔ x ∈ Y)) (N : ℕ) (p : Pt) :
    L1Error N p X K u ≤ L1Error N p Y K u + 32 / (N:ℝ) := by
  have h (Z : Config ℝ) : (∫ x, errorFn N p Z K u x) = L1Error N p Z K u :=
    tendsto_nhds_unique (limit_iff.mp (quad_limit (error_regular hK hv N p Z u)))
      (limit_iff.mp (error_limit hK hv N p Z u))
  rw [← h X,← h Y]
  exact single_site_test hs N p (fun Z => errorFn N p Z K u)
    (fun Z => regular_integrable (error_regular hK hv N p Z u))
    (fun _ => (error_bound hu K).trans (le_add_of_nonneg_left (Real.sqrt_nonneg _)))
    (fun _ he => by simp only [errorFn,he])

end PlanarLJ.Cap
