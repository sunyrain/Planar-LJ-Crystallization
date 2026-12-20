import CapShape
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap

variable {B : Bulk ℝ}
open Classical

variable {S : Surface ℝ} {u : Pt} {N : ℕ} {p : Pt} {X : Config ℝ}

private theorem det_reflection {ν : Pt} (h : unit ν) : |LinearMap.det (coord ν)| = 1 := by
  have he : (coord ν).comp (coord ν) = LinearMap.id := LinearMap.ext (coord_sq h)
  have hd := LinearMap.det_comp (coord ν) (coord ν)
  rw [he,LinearMap.det_id] at hd
  have hm : |LinearMap.det (coord ν)|^2 = 1 := by rw [sq_abs,pow_two,← hd]
  nlinarith [abs_nonneg (LinearMap.det (coord ν))]

theorem crystal_mass (hb : B.correct) (hs : S.correct B Real.sqrt) (hu : unit u) :
    volume.real {x | crystal B Real.sqrt S.c S.A u x} = B.b := by
  letI : Measure.IsAddHaarMeasure (volume : Measure Pt) := by
    change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ))
    infer_instance
  let ν : Pt := (u.2,u.1)
  let e : Pt := (0,1)
  have hν : unit ν := by simp only [unit,norm2,dot,ν] at hu ⊢; linarith
  have he : unit e := by norm_num [unit,norm2,dot,e]
  let L := Real.sqrt (B.b/S.A) • ((coord e).comp (coord ν))
  have heq : {x | crystal B Real.sqrt S.c S.A u x} = L '' {w | wulff S.c w} := by
    have h (w : Pt) : L w = scale (Real.sqrt (B.b/S.A)) (rot u w) := by
      ext <;> simp [L,coord_apply,e,ν,scale,rot,dot,perp] <;> left <;> ring
    ext x
    simp only [Set.mem_setOf_eq,crystal,Set.mem_image,h,eq_comm]
  have hf : Module.finrank ℝ Pt = 2 := by
    change Module.finrank ℝ (ℝ × ℝ) = 2
    simp [Module.finrank_prod]
  have ha := hs.2.1
  have hd := (div_pos hb.1 ha).le
  have hdet : |LinearMap.det L| = B.b/S.A := by
    unfold L
    rw [LinearMap.det_smul,hf,Real.sq_sqrt hd,
      LinearMap.det_comp,abs_mul,abs_mul,det_reflection he,det_reflection hν,
      abs_of_nonneg hd,mul_one,mul_one]
  rw [heq,measureReal_def,Measure.addHaar_image_linearMap,ENNReal.toReal_mul,hdet,
    ENNReal.toReal_ofReal hd,← measureReal_def,← area_is_volume hs,div_mul_cancel₀ _ ha.ne']

/-- A one-sided cover of the nonzero labels. A tile may be shared
fractionally. The leftover function permits trimming overloaded stars.
No disjointness, lower tile mass, or a priori particle support is needed. -/
structure Tiles (B : Bulk ℝ) (N : ℕ) (p : Pt) (X : Config ℝ) where
  t : Pt → Pt → ℝ
  bad : Pt → ℝ
  r : ℝ
  finite : ∀ x ∈ X, Integrable (t x) volume
  positive : ∀ x ∈ X, ∀ y, 0 ≤ t x y
  capacity : ∀ x ∈ X, (∫ y, t x y) ≤ B.b/N
  near : ∀ x ∈ X, ∀ y, t x y ≠ 0 → dist y (relocate Real.sqrt N p x) ≤ r
  integrable : Integrable bad volume
  nonneg : ∀ y, 0 ≤ bad y
  cover : ∀ᵐ y ∂volume, label Real.sqrt N p X y ≠ origin →
    1 ≤ (∑ x ∈ X.toFinset, t x y) + bad y

/-- Applied to nonnegative shifts of a test and its negative. Only
continuity near the *target* compact set is used. -/
theorem tile_bound (a : Tiles B N p X) (hx : X.Nodup)
    {K : Pt → Prop} (hK : IsCompact {x | K x}) (hv : Convex ℝ {x | K x})
    (hu : unit u) {φ : Pt → ℝ} (hc : Continuous φ) {C d : ℝ}
    (hC : 0 ≤ C) (hφ : ∀ x, φ x ∈ Set.Icc (0:ℝ) C) (hd : 0 < d)
    (modulus : ∀ y, K y → ∀ z, dist y z ≤ a.r → φ y ≤ φ z + d) :
    (∫ x in {x | K x}, φ x) ≤ B.b/N * vsum X (fun x => φ (relocate Real.sqrt N p x)+d)
      + C * ((∫ y, a.bad y) + L1Error N p X K u) := by
  let g := fun x => φ (relocate Real.sqrt N p x) + d
  let W := fun x y => g x * a.t x y
  let A := {x | K x}
  have hw (x) (h : x ∈ X.toFinset) : Integrable (W x) volume :=
    (a.finite x (List.mem_toFinset.mp h)).const_mul _
  have he := regular_integrable (error_regular hK hv N p X u)
  have herr : (∫ y, errorFn N p X K u y) = L1Error N p X K u :=
    tendsto_nhds_unique (limit_iff.mp (quad_limit (error_regular hK hv N p X u)))
      (limit_iff.mp (error_limit hK hv N p X u))
  have cmp : ∀ᵐ y ∂volume, A.indicator φ y ≤
      (∑ x ∈ X.toFinset, W x y) + C * (a.bad y + errorFn N p X K u y) := by
    filter_upwards [a.cover] with y hy
    have hp (x) (h : x ∈ X.toFinset) : 0 ≤ W x y :=
      mul_nonneg (add_nonneg (hφ _).1 hd.le) (a.positive x (List.mem_toFinset.mp h) y)
    have hs := Finset.sum_nonneg hp
    have h₀ := a.nonneg y
    have h₁ : 0 ≤ errorFn N p X K u y := Real.sqrt_nonneg _
    by_cases hk : K y
    · rw [Set.indicator_of_mem (show y ∈ A from hk)]
      by_cases hn : label Real.sqrt N p X y = origin
      · have eq : errorFn N p X K u y = 1 := by
          have hunit : norm2 (phase u) = 1 := by simp only [phase,normRot,show norm2 u = 1 from hu,mul_one]
          have heq : d2 origin (phase u) = 1 := by
            simpa [d2,csub,origin,dot,norm2] using hunit
          rw [errorFn,hn,if_pos hk,heq,Real.sqrt_one]
        rw [eq]
        linarith only [hs,(hφ y).2,mul_nonneg hC h₀]
      have hsum : φ y * (∑ x ∈ X.toFinset, a.t x y) ≤ ∑ x ∈ X.toFinset, W x y := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro x h
        have hx' := List.mem_toFinset.mp h
        unfold W
        by_cases ht : a.t x y = 0
        · simp [ht]
        exact mul_le_mul_of_nonneg_right (modulus y hk _ (a.near x hx' y ht))
          (a.positive x hx' y)
      linarith only [hsum,mul_le_mul_of_nonneg_left (hy hn) (hφ y).1,
        mul_le_mul_of_nonneg_right (hφ y).2 h₀,mul_nonneg hC h₁]
    · rw [Set.indicator_of_notMem (show y ∉ A from hk)]
      exact add_nonneg hs (mul_nonneg hC (add_nonneg h₀ h₁))
  have hsum := integrable_finset_sum X.toFinset hw
  have hle := integral_mono_ae ((integrable_indicator_iff hK.measurableSet).mpr
    (hc.continuousOn.integrableOn_compact hK)) (hsum.add ((a.integrable.add he).const_mul C)) cmp
  change (∫ y, A.indicator φ y) ≤ ∫ y, (∑ x ∈ X.toFinset, W x y) +
      C * (a.bad y + errorFn N p X K u y) at hle
  have hrest : Integrable (fun y => C * (a.bad y + errorFn N p X K u y)) volume :=
    (a.integrable.add he).const_mul C
  rw [integral_indicator hK.measurableSet,integral_add hsum hrest,
    integral_finset_sum _ hw,integral_const_mul,integral_add a.integrable he,herr] at hle
  apply hle.trans
  refine add_le_add ?_ le_rfl
  rw [vsum_finset hx,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x h
  unfold W
  rw [integral_const_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (a.capacity x (List.mem_toFinset.mp h))
    (add_nonneg (hφ _).1 hd.le)

end PlanarLJ.Cap
