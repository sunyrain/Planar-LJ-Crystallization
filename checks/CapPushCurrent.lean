import CapPushFit
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Push

open scoped ComplexConjugate

/-- The mean of the test along the actual, rescaled edge. It is
independent of orientation and integrates the Stokes term exactly. -/
def sample (Z : Layer) (F : Pt → ℂ) (a b : Pt) :=
  ∫ t in (0:ℝ)..1, F (Z.point a + t • (Z.point b - Z.point a))

def weightedEdge (Z : Layer) (F : Pt → ℂ) (a b : Pt) :=
  conj (sample Z F a b)*edgeFlux Z.X a b

def shiftTerm (Z : Layer) (F : Pt → ℂ) (x a b : Pt) (u : ℂ) :=
  conj (F (Z.point x)-sample Z F a b) * u

def Lip (F : Pt → ℂ) (L : ℝ) : Prop :=
  0 ≤ L ∧ ∀ x y, ‖F x-F y‖ ≤ L*dist x y

variable {F : Pt → ℂ} {L : ℝ} {a b c : Pt} {Z : Layer}

theorem weighted_odd (Z : Layer) (F : Pt → ℂ) : OddRule (weightedEdge Z F) := by
  intro a b
  rw [weightedEdge,weightedEdge,edgeFlux_neg,mul_neg]
  have he (t : ℝ) : Z.point b + (1-t) • (Z.point a - Z.point b) =
      Z.point a + t • (Z.point b - Z.point a) := by
    ext <;> simp <;> ring
  have hr : sample Z F b a = sample Z F a b := by
    simpa only [sample,he,sub_self,sub_zero] using
      (intervalIntegral.integral_comp_sub_left (a := (0:ℝ)) (b := 1)
        (fun t => F (Z.point b + t • (Z.point a - Z.point b))) 1).symm
  rw [hr]

theorem weighted_cut (hs : Loose Z.X) (F : Pt → ℂ) : Truncated (weightedEdge Z F) := by
  intro a b h
  rw [weightedEdge,edgeFlux_cutoff hs h,mul_zero]

theorem sample_integrable (Z : Layer) (hf : Continuous F) (a b : Pt) :
    IntervalIntegrable (fun t : ℝ => F (Z.point a + t • (Z.point b - Z.point a)))
      volume 0 1 :=
  (hf.comp (continuous_const.add (continuous_id.smul continuous_const))).intervalIntegrable _ _

theorem Lip.continuous (hf : Lip F L) : Continuous F := by
  apply LipschitzWith.continuous (K := ⟨L,hf.1⟩)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm]
  exact hf.2 x y

theorem Lip.sample_le (Z : Layer) (hf : Lip F L)
    {x : Pt} (ha : len x a ≤ 5) (hb : len x b ≤ 5) :
    ‖F (Z.point x) - sample Z F a b‖ ≤ 5*L*Z.ε := by
  have hm (y : Pt) (h : len x y ≤ 5) : Z.point y ∈ Metric.closedBall (Z.point x) (Z.ε*5) :=
    Metric.mem_closedBall'.mpr ((step_dist Z x y).trans (mul_le_mul_of_nonneg_left h Z.pos.le))
  have hr {t : ℝ} (h : t ∈ Set.Icc (0:ℝ) 1) :=
    (convex_closedBall _ _).add_smul_sub_mem (hm a ha) (hm b hb) h
  have ht : ‖∫ t in (0:ℝ)..1,
      F (Z.point x) - F (Z.point a + t • (Z.point b - Z.point a))‖ ≤
      5*L*Z.ε*|(1:ℝ)-0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t h
    rw [Set.uIoc_of_le zero_le_one] at h
    exact (hf.2 _ _).trans ((mul_le_mul_of_nonneg_left
      (Metric.mem_closedBall'.mp (hr ⟨h.1.le,h.2⟩)) hf.1).trans_eq (by ring))
  rw [intervalIntegral.integral_sub (intervalIntegrable_const (c := F (Z.point x)))
    (sample_integrable Z hf.continuous a b),intervalIntegral.integral_const,
    sub_zero,one_smul,abs_one,mul_one] at ht
  exact ht

private theorem shift_le (Z : Layer) (hf : Lip F L)
    {x : Pt} (ha : len x a ≤ 5) (hb : len x b ≤ 5) (u : ℂ) :
    ‖shiftTerm Z F x a b u‖ ≤ 5*L*Z.ε*‖u‖ := by
  rw [shiftTerm,norm_mul,Complex.norm_conj]
  exact mul_le_mul_of_nonneg_right (hf.sample_le Z ha hb) (norm_nonneg _)

private theorem self_bound (a : Pt) : len a a ≤ 5 := by
  rw [← dist_complex,dist_self]
  norm_num

private theorem out_shift (hf : Lip F L) (hs : Loose Z.X) (a b : Pt) :
    ‖shiftTerm Z F a a b (edgeFlux Z.X a b)‖ ≤ 5*L*Z.ε*‖edgeFlux Z.X a b‖ := by
  rcases lt_or_ge (len a b) (21/10) with h|h
  · exact shift_le Z hf (self_bound _) (by linarith) _
  simp [shiftTerm,edgeFlux_cutoff hs h]

private theorem in_shift (hf : Lip F L) (hs : Loose Z.X) (a b : Pt) :
    ‖shiftTerm Z F a b a (edgeFlux Z.X b a)‖ ≤ 5*L*Z.ε*‖edgeFlux Z.X b a‖ := by
  rcases lt_or_ge (len b a) (21/10) with h|h
  · exact shift_le Z hf (by rw [len_symm]; linarith) (self_bound _) _
  simp [shiftTerm,edgeFlux_cutoff hs h]

namespace Piece

def shifted (Z : Layer) (F : Pt → ℂ) (g : Piece) :=
  conj (F (Z.point g.rep))*g.current (edgeFlux Z.X) - g.current (weightedEdge Z F)

def model (Z : Layer) (F : Pt → ℂ) : Piece → ℂ
  | face a b c _ _ _ =>
    let w := tint a b c
    shiftTerm Z F a a b (refEdge w a b) + shiftTerm Z F a b c (refEdge w b c) +
      shiftTerm Z F a c a (refEdge w c a)
  | side _ _ _ _ | lone _ _ | hull _ _ _ _ => 0

variable {α β γ : ℝ} {g : Piece}

private theorem close_face (hf : Lip F L) (hs : Loose Z.X)
    (hg : (face a b c α β γ).Shape) (hd : Delaunay Z.X a b c) :
    ‖(face a b c α β γ).shifted Z F - (face a b c α β γ).model Z F‖ ≤
      5000*L*Z.ε*(face a b c α β γ).cost := by
  let e := fun x y => edgeFlux Z.X x y-refEdge (tint a b c) x y
  have he : (face a b c α β γ).shifted Z F - (face a b c α β γ).model Z F =
      shiftTerm Z F a a b (e a b) + shiftTerm Z F a b c (e b c) + shiftTerm Z F a c a (e c a) := by
    simp only [e,shifted,rep,current,weightedEdge,model,shiftTerm,map_sub]
    ring
  have h₁ : len a b ≤ 5 := by linarith only [hg.2.2.2.1]
  have h₂ : len a c ≤ 5 := by rw [len_symm]; linarith only [hg.2.2.2.2.1]
  have ht := (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add (shift_le Z hf (self_bound a) h₁ (e a b))
      (shift_le Z hf h₁ h₂ (e b c)))) (shift_le Z hf h₂ (self_bound a) (e c a)))
  have hl : 0 ≤ 5*L*Z.ε := mul_nonneg (mul_nonneg (by norm_num) hf.1) Z.pos.le
  rw [he]
  apply ht.trans
  rw [← mul_add,← mul_add]
  exact (mul_le_mul_of_nonneg_left (face_fit hg hs hd) hl).trans_eq (by ring)

theorem close_model (hf : Lip F L) (hs : Loose Z.X) (hg : g.Shape) (hd : g.OnMesh Z.X) :
    ‖g.shifted Z F - g.model Z F‖ ≤ 5000*L*Z.ε*g.cost := by
  have hl : 0 ≤ 5*L*Z.ε := mul_nonneg (mul_nonneg (by norm_num) hf.1) Z.pos.le
  have hp : g.mass ≤ g.cost := le_add_of_nonneg_right (by positivity)
  have h₀ := mass_nonneg hg
  cases g with
  | face a b c α β γ => exact close_face hf hs hg hd
  | lone a α =>
    rw [shifted,current,current,model,mul_zero,sub_zero,sub_zero,norm_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hf.1) Z.pos.le) (cost_nonneg hg)
  | side a b α β =>
    rw [shifted,current,current,model,sub_zero,rep,weightedEdge,← sub_mul,← map_sub]
    apply (out_shift hf hs a b).trans
    have he : ‖edgeFlux Z.X a b‖ ≤ 1000*(side a b α β).cost := by
      have hu := current_le hg (price_of_mesh hs hd)
      rw [current] at hu
      linarith only [hu,hp,h₀]
    exact (mul_le_mul_of_nonneg_left he hl).trans_eq (by ring)
  | hull a b c α =>
    have he : (hull a b c α).shifted Z F - (hull a b c α).model Z F =
        (shiftTerm Z F a a b (edgeFlux Z.X a b) + shiftTerm Z F a c a (edgeFlux Z.X c a))/2 := by
      simp only [shifted,current,model,rep,weightedEdge,shiftTerm,map_sub]
      ring
    have hu : ‖edgeFlux Z.X a b‖ + ‖edgeFlux Z.X c a‖ ≤ 2000*(hull a b c α).cost := by
      obtain ⟨h₁,h₂⟩ := price_of_mesh hs hd
      linarith only [h₁,h₂,hp,h₀,hull_mass (a:=a) (b:=b) (c:=c) hg,
        (show (0:ℝ) ≤ Dcost by norm_num [Dcost])]
    rw [he,norm_div,Complex.norm_two,div_le_iff₀ (by norm_num)]
    apply ((norm_add_le _ _).trans (add_le_add (out_shift hf hs a b) (in_shift hf hs a c))).trans
    rw [← mul_add]
    exact (mul_le_mul_of_nonneg_left hu hl).trans_eq (by ring)

end Piece
end PlanarLJ.Cap.Push
