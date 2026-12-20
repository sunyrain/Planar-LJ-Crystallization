import CapProof
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap

open Set
variable {B : Bulk ℝ} {X : Config ℝ} {N : ℕ} {a b c p x y : Pt}

/-- The open macroscopic face used by the original label witness. -/
def openFace (N : ℕ) (p a b c : Pt) : Set Pt :=
  {z | OpenTri (relocate Real.sqrt N p a) (relocate Real.sqrt N p b)
    (relocate Real.sqrt N p c) z}

theorem openFace_measurable (N : ℕ) (p a b c : Pt) :
    MeasurableSet (openFace N p a b c) := by
  have h (u v : Pt) : MeasurableSet {z : Pt | leftOf u v z} :=
    (isOpen_lt continuous_const
      (show Continuous (fun z : Pt => cross (csub v u) (csub z u)) by
        simp only [cross,csub]; fun_prop)).measurableSet
  let f := relocate Real.sqrt N p
  exact (h (f a) (f b)).inter ((h (f b) (f c)).inter (h (f c) (f a)))

/-- Swapping coordinates splits the open unit square, apart from its
null diagonal, into two triangles of equal area. -/
def halfSquare := {z : Pt | 0 < z.1 ∧ z.1 < z.2 ∧ z.2 < 1}

private theorem half_volume :
    volume halfSquare ≠ ⊤ ∧ volume.real halfSquare = 1/2 := by
  let U := (Ioo (0:ℝ) 1) ×ˢ (Ioo (0:ℝ) 1)
  let V := Prod.swap ⁻¹' halfSquare
  have hU : volume U = 1 := by
    change ((volume : Measure ℝ).prod volume) (_ ×ˢ _) = _
    rw [Measure.prod_prod,Real.volume_Ioo]
    norm_num
  have hm : MeasurableSet halfSquare :=
    (isOpen_lt continuous_const continuous_fst).measurableSet.inter
      ((isOpen_lt continuous_fst continuous_snd).measurableSet.inter
        (isOpen_lt continuous_snd continuous_const).measurableSet)
  have hs : volume V = volume halfSquare := by
    change ((volume : Measure ℝ).prod volume) (Prod.swap ⁻¹' halfSquare) =
      ((volume : Measure ℝ).prod volume) halfSquare
    rw [← Measure.map_apply measurable_swap hm,Measure.prod_swap]
  have hd : volume {z : Pt | z.1 = z.2} = 0 := by
    change ((volume : Measure ℝ).prod volume) _ = _
    rw [Measure.prod_apply (isClosed_eq continuous_fst continuous_snd).measurableSet]
    have hf (r : ℝ) : Prod.mk r ⁻¹' {z : Pt | z.1 = z.2} = {r} := by
      ext s
      exact eq_comm
    simp only [hf,measure_singleton,lintegral_zero]
  have he : U =ᵐ[volume] (halfSquare ∪ V : Set Pt) := by
    have hz : ∀ᵐ z : Pt ∂volume, z.1 ≠ z.2 := by
      rw [ae_iff]
      simpa using hd
    filter_upwards [hz] with z hz'
    apply propext
    change (0 < z.1 ∧ z.1 < 1) ∧ (0 < z.2 ∧ z.2 < 1) ↔
      (0 < z.1 ∧ z.1 < z.2 ∧ z.2 < 1) ∨ (0 < z.2 ∧ z.2 < z.1 ∧ z.1 < 1)
    constructor
    · rintro ⟨⟨h₁,h₂⟩,h₃,h₄⟩
      exact (lt_or_gt_of_ne hz').imp (fun h => ⟨h₁,h,h₄⟩) (fun h => ⟨h₃,h,h₂⟩)
    rintro (⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃⟩) <;> exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩
  have hdis : Disjoint halfSquare V :=
    Set.disjoint_left.mpr fun _ hu hv => hu.2.1.not_gt hv.2.1
  have heq := measure_congr he
  rw [hU,measure_union hdis (measurable_swap hm),hs] at heq
  have hf : volume halfSquare ≠ ⊤ := by
    intro h
    simp [h] at heq
  have hr := congrArg ENNReal.toReal heq
  rw [ENNReal.toReal_one,ENNReal.toReal_add hf hf] at hr
  exact ⟨hf,by unfold Measure.real; linarith only [hr]⟩

def triangleMap (a b c : Pt) :=
  Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ)
    !![b.1-c.1,c.1-a.1;b.2-c.2,c.2-a.2]

theorem triangle_det (a b c : Pt) : LinearMap.det (triangleMap a b c) = turn a b c := by
  rw [triangleMap,LinearMap.det_toLin,Matrix.det_fin_two_of]
  simp only [turn,cross,csub]
  ring

theorem triangle_image (ht : 0 < turn a b c) :
    {z | OpenTri a b c z} = (fun z => z+a) '' (triangleMap a b c '' halfSquare) := by
  ext z
  constructor
  · intro h
    have h₁ : 0 < turn a b z := h.1
    have h₂ : 0 < turn b c z := h.2.1
    have h₃ : 0 < turn c a z := h.2.2
    let u : Pt := (turn c a z / turn a b c,(turn c a z + turn a b z) / turn a b c)
    have htot := planeAverage (f := fun _ : Pt => (1:ℝ)) ⟨0,0,1,by simp⟩ a b c z
    have hu : u ∈ halfSquare := ⟨div_pos h₃ ht,
      (div_lt_div_iff_of_pos_right ht).mpr (by linarith),
      (div_lt_one ht).mpr (by linarith)⟩
    refine ⟨_,⟨u,hu,rfl⟩,?_⟩
    rw [triangleMap,Matrix.toLin_finTwoProd_apply]
    ext <;> simp only [Prod.fst_add,Prod.snd_add,u] <;>
      field_simp <;> simp only [turn,cross,csub] <;> ring
  rintro ⟨_,⟨u,hu,rfl⟩,rfl⟩
  have h₁ : turn a b (triangleMap a b c u + a) = turn a b c*(u.2-u.1) := by
    rw [triangleMap,Matrix.toLin_finTwoProd_apply]
    simp only [turn,cross,csub,Prod.fst_add,Prod.snd_add]; ring
  have h₂ : turn b c (triangleMap a b c u + a) = turn a b c*(1-u.2) := by
    rw [triangleMap,Matrix.toLin_finTwoProd_apply]
    simp only [turn,cross,csub,Prod.fst_add,Prod.snd_add]; ring
  have h₃ : turn c a (triangleMap a b c u + a) = turn a b c*u.1 := by
    rw [triangleMap,Matrix.toLin_finTwoProd_apply]
    simp only [turn,cross,csub,Prod.fst_add,Prod.snd_add]; ring
  change 0 < turn a b (triangleMap a b c u + a) ∧
    0 < turn b c (triangleMap a b c u + a) ∧ 0 < turn c a (triangleMap a b c u + a)
  rw [h₁,h₂,h₃]
  exact ⟨mul_pos ht (sub_pos.mpr hu.2.1),mul_pos ht (sub_pos.mpr hu.2.2),mul_pos ht hu.1⟩

private theorem interior_turn (h : OpenTri a b c y) : 0 < turn a b c := by
  have ht := planeAverage (f := fun _ : Pt => (1:ℝ)) ⟨0,0,1,by simp⟩ a b c y
  linarith only [ht,show 0 < turn a b y from h.1,show 0 < turn b c y from h.2.1,
    show 0 < turn c a y from h.2.2]

private theorem triangle_volume (a b c : Pt) :
    volume {z | OpenTri a b c z} =
      ENNReal.ofReal (turn a b c) * volume halfSquare := by
  by_cases ht : 0 < turn a b c
  · letI : Measure.IsAddHaarMeasure (volume : Measure Pt) := by
      change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ))
      infer_instance
    rw [triangle_image ht,Set.image_add_right,measure_preimage_add_right,
      Measure.addHaar_image_linearMap,triangle_det,abs_of_pos ht]
  have he : {z | OpenTri a b c z} = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun _ h => ht (interior_turn h)
  rw [he,measure_empty,ENNReal.ofReal_of_nonpos (le_of_not_gt ht),zero_mul]

theorem openFace_finite (N : ℕ) (p a b c : Pt) : volume (openFace N p a b c) ≠ ⊤ := by
  rw [openFace,triangle_volume]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top half_volume.1

theorem turn_relocate (N : ℕ) (p a b c : Pt) :
    turn (relocate Real.sqrt N p a) (relocate Real.sqrt N p b) (relocate Real.sqrt N p c) =
      turn a b c / (N:ℝ) := by
  let t := 1/√(N:ℝ)
  have he : turn (relocate Real.sqrt N p a) (relocate Real.sqrt N p b)
      (relocate Real.sqrt N p c) = turn a b c * t^2 := by
    simp only [relocate,natR_real,turn,cross,csub,scale,t]
    ring
  rw [he,show t^2 = 1/(N:ℝ) by rw [show t = 1/√(N:ℝ) from rfl,div_pow,one_pow,
    Real.sq_sqrt (by positivity)]]
  ring

theorem openFace_area_eq (hg : GoodTriple X a b c) (N : ℕ) (p : Pt) :
    volume.real (openFace N p a b c) = turn a b c / (2*(N:ℝ)) := by
  have hp : 0 < turn a b c := hg.2.2.2.1
  rw [Measure.real,openFace,triangle_volume,turn_relocate,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity),← measureReal_def,half_volume.2]
  ring

theorem openFace_area (hg : GoodTriple X a b c) (N : ℕ) (p : Pt) :
    volume.real (openFace N p a b c) ≤ turn a b c / (2*(N:ℝ)) :=
  (openFace_area_eq hg N p).le

private theorem face_radius {R : ℝ} (h : OpenTri a b c y)
    (hb : dist b a ≤ R) (hc : dist c a ≤ R) : dist y a ≤ R := by
  obtain ⟨_,⟨u,hu,rfl⟩,rfl⟩ := (triangle_image (interior_turn h)).subset h
  have he : triangleMap a b c u = u.1 • (b-a) + (u.2-u.1) • (c-a) := by
    rw [triangleMap,Matrix.toLin_finTwoProd_apply]
    ext <;> simp <;> ring
  rw [dist_eq_norm] at hb hc
  change dist (triangleMap a b c u + a) a ≤ R
  rw [dist_eq_norm,add_sub_cancel_right,he]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_of_nonneg hu.1.le,
    Real.norm_of_nonneg (sub_nonneg.mpr hu.2.1.le)]
  have hr := (norm_nonneg _).trans hb
  linarith only [mul_le_mul_of_nonneg_left hb hu.1.le,
    mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hu.2.1.le),
    mul_le_of_le_one_left hr hu.2.2.le]

private theorem bond_scaled (h : bond a b) (N : ℕ) (p : Pt) :
    dist (relocate Real.sqrt N p a) (relocate Real.sqrt N p b) ≤ 2 / √(N : ℝ) := by
  have h₂ : dist a b ≤ 2 := by
    nlinarith only [(distance_bounds a b).1,h.2]
  have he : dist (relocate Real.sqrt N p a) (relocate Real.sqrt N p b) =
      1 / √(N:ℝ) * dist a b := by
    rw [Prod.dist_eq,Prod.dist_eq]
    simp only [relocate,natR_real,csub,scale,Real.dist_eq,sub_sub_sub_cancel_right,
      ← mul_sub,abs_mul,abs_of_nonneg (show (0:ℝ) ≤ 1/√(N:ℝ) by positivity)]
    rw [mul_max_of_nonneg _ _ (by positivity)]
  rw [he]
  exact (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 1/√(N:ℝ))).trans_eq (by ring)

theorem openFace_near (hg : GoodTriple X a b c)
    (hx : x = a ∨ x = b ∨ x = c) (hy : y ∈ openFace N p a b c) :
    dist y (relocate Real.sqrt N p x) ≤ 2 / √(N : ℝ) := by
  obtain ⟨_,_,_,_,h₁,h₂,h₃⟩ := hg
  have h₁' := bond_scaled h₁ N p
  have h₂' := bond_scaled h₂ N p
  have h₃' := bond_scaled h₃ N p
  have rev {u v : Pt} (h : dist u v ≤ 2 / √(N : ℝ)) : dist v u ≤ 2 / √(N : ℝ) :=
    (dist_comm v u).le.trans h
  rcases hx with rfl|rfl|rfl
  · exact face_radius hy (rev h₁') h₃'
  · exact face_radius ⟨hy.2.1,hy.2.2,hy.1⟩ (rev h₂') h₁'
  · exact face_radius ⟨hy.2.2,hy.1,hy.2.1⟩ (rev h₃') h₂'

private theorem penal_weight {r : ℝ} (h : bond a b) (hr : -3 ≤ r ∧ r ≤ 3) :
    ((d2 a b - 1)*r)^2 ≤ 54 * penal Real.sqrt (d2 a b) := by
  let t := d2 a b
  have hp : 0 < t := by unfold t; linarith only [h.1]
  have hu : t ≤ 1.05 := by unfold t; linarith only [h.2]
  have ht : t^4 ≤ 1.25 := (pow_le_pow_left₀ hp.le hu 4).trans (by norm_num)
  have hs : √t ≤ 1.05 := by rw [Real.sqrt_le_iff]; constructor <;> linarith
  have hs' := pow_le_pow_left₀ (by positivity) (add_le_add_right hs 1) 2
  have hr' : r^2 ≤ 9 := by nlinarith only [hr.1,hr.2]
  have hsq : (√t+1)^2*r^2*t^4 ≤ 54 :=
    (mul_le_mul (mul_le_mul hs' hr' (sq_nonneg _) (by positivity)) ht
      (by positivity) (by positivity)).trans (by norm_num : (1.05+1)^2*9*(1.25:ℝ) ≤ 54)
  have he : t-1 = (√t-1)*(√t+1) := by nlinarith only [Real.sq_sqrt hp.le]
  change ((t-1)*r)^2 ≤ 54 * ((√t-1)^2/t^4)
  rw [he,← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hsq (sq_nonneg (√t-1))]

/-- Heron's identity compared with the unit equilateral triangle.
The estimate controls area errors on either side of the ideal area. -/
theorem turn_excess_small (hb : B.correct) (hg : GoodTriple X a b c) :
    (turn a b c - B.b)^2 ≤ 27/2 * (penal Real.sqrt (d2 a b) +
      penal Real.sqrt (d2 b c) + penal Real.sqrt (d2 c a)) := by
  obtain ⟨_,_,_,ht,h₁,h₂,h₃⟩ := hg
  change 0 < turn a b c at ht
  have hscale : 12*(turn a b c-B.b)^2 ≤ (4*(turn a b c^2-B.b^2))^2 := by
    rw [show 4*(turn a b c^2-B.b^2) = 4*(turn a b c+B.b)*(turn a b c-B.b) by ring,mul_pow]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    nlinarith only [hb.2.1,sq_nonneg (turn a b c),mul_pos ht hb.1]
  let u := 2*d2 b c+2*d2 c a-d2 a b-1
  let v := 1+2*d2 c a-d2 b c
  let w := 3-d2 c a
  have heron : 4*(turn a b c^2-B.b^2) =
      (d2 a b-1)*u + (d2 b c-1)*v + (d2 c a-1)*w := by
    simp only [u,v,w,d2,norm2,dot,csub,turn,cross]
    linear_combination -hb.2.1
  have hu : -3 ≤ u ∧ u ≤ 3 := by unfold u; constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2]
  have hv : -3 ≤ v ∧ v ≤ 3 := by unfold v; constructor <;> linarith only [h₂.1,h₂.2,h₃.1,h₃.2]
  have hw : -3 ≤ w ∧ w ≤ 3 := by unfold w; constructor <;> linarith only [h₃.1,h₃.2]
  have hs (x y z : ℝ) : (x+y+z)^2 ≤ 3*(x^2+y^2+z^2) := by
    linarith only [sq_nonneg (x-y),sq_nonneg (y-z),sq_nonneg (z-x)]
  rw [heron] at hscale
  linarith only [hscale.trans (hs _ _ _),penal_weight h₁ hu,penal_weight h₂ hv,penal_weight h₃ hw]

theorem turn_excess (hb : B.correct) (hg : GoodTriple X a b c) :
    (turn a b c - B.b)^2 ≤ 1000 * (penal Real.sqrt (d2 a b) +
      penal Real.sqrt (d2 b c) + penal Real.sqrt (d2 c a)) := by
  linarith only [turn_excess_small hb hg,sq_nonneg (turn a b c-B.b)]

end PlanarLJ.Cap
