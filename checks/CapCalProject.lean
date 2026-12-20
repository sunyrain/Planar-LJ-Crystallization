import CapCalDerivative
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Calibration

open Smooth Push.Chain Metric
open scoped ContDiff
open Classical

variable {μ : Measure Pt} {z : Pt → Pt} {G : Gradient μ z} {I : Interface G}
  {B : Bulk ℝ} {a b v : Pt} {f g A B' X Y φ : Pt → ℝ}

private theorem linear (H : Slope μ f A B') (J : Slope μ g X Y) (b : Pt) :
    Slope μ (fun x => f x*b.1+g x*b.2) (fun x => A x*b.1+X x*b.2)
      (fun x => B' x*b.1+Y x*b.2) := by
  refine ⟨(H.field.mul_const _).add (J.field.mul_const _),
    (H.fst.mul_const _).add (J.fst.mul_const _),
    (H.snd.mul_const _).add (J.snd.mul_const _),?_,?_⟩
  · exact (H.along₁.mul_const _).add (J.along₁.mul_const _) (H.field.mul_const _)
      (J.field.mul_const _) (H.fst.mul_const _) (J.fst.mul_const _)
  exact (H.along₂.mul_const _).add (J.along₂.mul_const _) (H.field.mul_const _)
    (J.field.mul_const _) (H.snd.mul_const _) (J.snd.mul_const _)

def px (I : Interface G) (a b x : Pt) :=
  (G.a.d x-I.x.d x*a.1)*b.1 + (G.b.d x-I.x.d x*a.2)*b.2

def py (I : Interface G) (a b x : Pt) :=
  (G.c.d x-I.y.d x*a.1)*b.1 + (G.d.d x-I.y.d x*a.2)*b.2

def weight (I : Interface G) (c : Pt → ℝ) (κ : ℝ) (a b v x : Pt) :=
  κ * (|along v (px I a b) (py I a b) x| +
    |along v (px I a (perp b)) (py I a (perp b)) x|) +
  price c a v * |along v I.x.d I.y.d x|

def work (I : Interface G) (c : Pt → ℝ) (κ : ℝ) (φ : Pt → ℝ) (a b v : Pt) :=
  κ * (directionalCost μ φ v (px I a b) (py I a b) +
    directionalCost μ φ v (px I a (perp b)) (py I a (perp b))) +
  price c a v * directionalCost μ φ v I.x.d I.y.d

variable [IsFiniteMeasure μ]

theorem solid_slope (hz : Continuum.Field B I) :
    Slope μ (solid z) I.x.d I.y.d := by
  obtain ⟨_,_,_,hp⟩ := hz.bounded
  exact I.slope (bounded_parts hp hz.integrable).2.2.integrable

theorem projection (hz : Continuum.Field B I) (a b : Pt) :
    Slope μ (fun x => residual a b (z x)) (px I a b) (py I a b) := by
  have hf : Slope μ (Prod.fst ∘ z) G.a.d G.c.d :=
    ⟨hz.integrable.fst,G.a.integrable,G.c.integrable,G.a.action,G.c.action⟩
  have hg : Slope μ (Prod.snd ∘ z) G.b.d G.d.d :=
    ⟨hz.integrable.snd,G.b.integrable,G.d.integrable,G.b.action,G.d.action⟩
  have he : (fun x => residual a b (z x)) =
      (fun x => ((z x).1-solid z x*a.1)*b.1 + ((z x).2-solid z x*a.2)*b.2) := by
    ext x
    simp only [residual,dot,solid,Prod.fst_sub,Prod.snd_sub,
      Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  rw [he]
  exact linear (hf.residual (solid_slope hz) _) (hg.residual (solid_slope hz) _) b

theorem weight_integrable (hz : Continuum.Field B I) (c : Pt → ℝ) (κ : ℝ) (a b v : Pt) :
    Integrable (weight I c κ a b v) μ :=
  (((along_integrable (projection hz a b) v).abs.add
    (along_integrable (projection hz a (perp b)) v).abs).const_mul κ).add
      ((along_integrable (solid_slope hz) v).abs.const_mul _)

omit [IsFiniteMeasure μ] in
theorem weighted_int (hf : Integrable f μ) (hφ : Test φ) :
    Integrable (fun x => φ x*f x) μ := by
  simp_rw [mul_comm (φ _)]
  exact int_test hf hφ

theorem work_eq (hz : Continuum.Field B I) (c : Pt → ℝ) (κ : ℝ) (hφ : Test φ)
    (a b v : Pt) : work I c κ φ a b v = ∫ x, φ x * weight I c κ a b v x ∂μ := by
  have hi := weighted_int (along_integrable (projection hz a b) v).abs hφ
  have hj := weighted_int (along_integrable (projection hz a (perp b)) v).abs hφ
  have hk := weighted_int (along_integrable (solid_slope hz) v).abs hφ
  simp only [weight,work,directionalCost,mul_add,mul_left_comm (φ _) κ,
    mul_left_comm (φ _) (price c a v)]
  erw [integral_add ((hi.const_mul κ).add (hj.const_mul κ)) (hk.const_mul _),
    integral_add (hi.const_mul κ) (hj.const_mul κ)]
  simp only [integral_const_mul]

end PlanarLJ.Cap.Calibration
