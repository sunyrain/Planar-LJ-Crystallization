import LabelCover
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
open PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction
noncomputable section
namespace PlanarLJ.RealCheck

open MeasureTheory Set

private theorem det_involution {f : Pt →ₗ[ℝ] Pt} (hf : Function.Involutive f) :
    |LinearMap.det f| = 1 := by
  have he : f.comp f = LinearMap.id := LinearMap.ext hf
  have h := LinearMap.det_comp f f
  rw [he,LinearMap.det_id] at h
  have hm : |LinearMap.det f|^2 = 1 := by rw [sq_abs,pow_two,← h]
  nlinarith [abs_nonneg (LinearMap.det f)]

private theorem volume_involution {f : Pt →ₗ[ℝ] Pt} (hf : Function.Involutive f) (U : Set Pt) :
    volume (f ⁻¹' U) = volume U := by
  letI : Measure.IsAddHaarMeasure (volume : Measure Pt) := by
    change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ))
    infer_instance
  have h := det_involution hf
  have hn : LinearMap.det f ≠ 0 := fun eq => by rw [eq, abs_zero] at h; exact zero_ne_one h
  rw [Measure.addHaar_preimage_linearMap volume hn,abs_inv,h,inv_one,ENNReal.ofReal_one,one_mul]

def flipShear (t : ℝ) : Pt →ₗ[ℝ] Pt where
  toFun x := (-(x.1+t*x.2),x.2)
  map_add' x y := by ext <;> simp; ring
  map_smul' r x := by ext <;> simp; ring

private theorem shear_sq (t : ℝ) : Function.Involutive (flipShear t) := by
  intro x
  change (-(-(x.1+t*x.2)+t*x.2),x.2) = x
  apply Prod.ext
  · dsimp; ring
  · rfl

def stripSet (ν : Pt) (t a b : ℝ) : Set Pt :=
  coord ν ⁻¹' (flipShear t ⁻¹' (Icc (-b) (-a) ×ˢ Icc (-1/2) (1/2)))

theorem mem_strip {x ν : Pt} {t a b : ℝ} :
    x ∈ stripSet ν t a b ↔ (a ≤ proj ν t x ∧ proj ν t x ≤ b) ∧ |dot x ν| ≤ 1/2 := by
  change ((-b ≤ -proj ν t x ∧ -proj ν t x ≤ -a) ∧
    (-1/2 ≤ dot x ν ∧ dot x ν ≤ 1/2)) ↔ _
  rw [neg_le_neg_iff,neg_le_neg_iff,abs_le,neg_div]
  tauto

theorem strip_area {ν : Pt} (hu : unit ν) (t : ℝ) {a b : ℝ} (hab : a ≤ b) :
    volume.real (stripSet ν t a b) = b-a := by
  unfold Measure.real stripSet
  rw [volume_involution (coord_sq hu),volume_involution (shear_sq t)]
  change ((volume.prod volume) (Icc (-b) (-a) ×ˢ Icc (-1/2:ℝ) (1/2))).toReal = _
  rw [Measure.prod_prod,ENNReal.toReal_mul]
  change volume.real (Icc (-b) (-a)) * volume.real (Icc (-1/2:ℝ) (1/2)) = _
  rw [Real.volume_real_Icc_of_le (neg_le_neg hab),Real.volume_real_Icc_of_le (by norm_num)]
  ring

theorem strip_compact {ν : Pt} (hu : unit ν) (t a b : ℝ) :
    IsCompact (stripSet ν t a b) := by
  have inv (f : Pt →ₗ[ℝ] Pt) (hf : Function.Involutive f) (U : Set Pt) :
      f ⁻¹' U = f '' U := by
    ext x
    exact ⟨fun h => ⟨f x,h,hf x⟩,by rintro ⟨y,hy,rfl⟩; exact show f (f y) ∈ U by rwa [hf]⟩
  rw [stripSet,inv _ (coord_sq hu),inv _ (shear_sq t)]
  exact ((isCompact_Icc.prod isCompact_Icc).image (flipShear t).continuous_of_finiteDimensional).image
    (coord ν).continuous_of_finiteDimensional

theorem rect_strip (ν : Pt) (p : ℝ) :
    rectSet ν p = stripSet ν 0 (-(p/2)) (p/2) := by
  ext x
  rw [mem_strip]
  simp only [rectSet,mem_setOf_eq,proj,sx,coord_apply,zero_mul,add_zero,abs_le]
  tauto

theorem rect_area {ν : Pt} (hu : unit ν) {p : ℝ} (hp : 0 < p) :
    volume.real (rectSet ν p) = p := by
  rw [rect_strip,strip_area hu _ (by linarith)]
  ring

def rectErr (ν : Pt) (p T : ℝ) (X : Config ℝ) (x : Pt) :=
  ‖asComplex (label Real.sqrt 1 0 X (scale T x)) -
     (rectSet ν p).indicator (fun _ => (1:ℂ)) x‖

theorem rect_integrable {ν : Pt} (hu : unit ν) (p : ℝ) {T : ℝ} (hT : 0 < T) (X : Config ℝ) :
    Integrable (rectErr ν p T X) volume := by
  letI : Measure.IsAddHaarMeasure (volume : Measure Pt) := by
    change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ))
    infer_instance
  let L : Pt →ₗ[ℝ] Pt := T • LinearMap.id
  have hL : Function.Injective L := fun x y h => smul_right_injective Pt hT.ne' h
  have hcv : Convex ℝ (rectSet ν p) := by
    rw [rect_strip,stripSet]
    exact (((convex_Icc _ _).prod (convex_Icc _ _)).linear_preimage (flipShear _)).linear_preimage _
  have hco : IsCompact (rectSet ν p) := by rw [rect_strip]; exact strip_compact hu _ _ _
  let K (x : Pt) := x ∈ L '' rectSet ν p
  have hK : IsCompact {x | K x} := hco.image L.continuous_of_finiteDimensional
  have hi := (regular_integrable (error_regular hK (hcv.linear_image L) 1 (0:Pt) X (1,0))).comp_smul hT.ne'
  have he : rectErr ν p T X = fun x : Pt => errorFn 1 0 X K (1,0) (T • x) := by
    funext x
    have hk : K (T • x) ↔ x ∈ rectSet ν p := by
      change L x ∈ L '' rectSet ν p ↔ _
      exact ⟨by rintro ⟨y,hy,h⟩; rwa [← hL h],fun h => ⟨x,h,rfl⟩⟩
    have h1 : asComplex (phase (1,0)) = 1 := by
      rw [phase_complex,show asComplex (1,0) = 1 from rfl,one_pow]
    have h0 : asComplex origin = 0 := rfl
    have hs : scale T x = T • x := rfl
    unfold rectErr errorFn
    rw [hs,← complex_dist]
    by_cases hz : x ∈ rectSet ν p
    · rw [Set.indicator_of_mem hz, if_pos (hk.mpr hz),h1]
    · rw [Set.indicator_of_notMem hz, if_neg (mt hk.mp hz),h0]
  rw [he]
  exact hi

end PlanarLJ.RealCheck
