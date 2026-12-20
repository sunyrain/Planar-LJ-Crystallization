import CapCalFlux
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Calibration

open Smooth Push.Chain Metric
open scoped ContDiff
open Classical

private theorem axis (x : Pt) : ∃ b : Pt, unit b ∧ ∃ t : ℝ, x = t • b := by
  let u := Push.asComplex x
  let w := Push.Riesz.direction u
  refine ⟨Push.xy w,?_,‖u‖,?_⟩
  · rw [unit,Push.norm_xy,show ‖w‖ = 1 from Push.Riesz.direction_unit _,one_pow]
  have h : ‖u‖ • w = u := Push.Riesz.direction_scale u
  have he : Push.xy (‖u‖ • w) = ‖u‖ • Push.xy w := by
    ext <;> simp [Push.xy,Complex.real_smul]
  rw [← he,h]
  rfl

private theorem normal_axis (x : Pt) : ∃ v : Pt, unit v ∧ dot (perp v) x = 0 := by
  obtain ⟨v,hv,t,rfl⟩ := axis x
  refine ⟨v,hv,?_⟩
  simp [dot,perp]
  ring

private theorem shared_axis (x y : Pt) (h : x.1*y.2-x.2*y.1 = 0) :
    ∃ v : Pt, unit v ∧ dot (perp v) x = 0 ∧ dot (perp v) y = 0 := by
  by_cases hx : x = 0
  · obtain ⟨v,hv,hv'⟩ := normal_axis y
    exact ⟨v,hv,by simp [hx,dot],hv'⟩
  obtain ⟨v,hv,t,rfl⟩ := axis x
  have ht : t ≠ 0 := fun hh => hx (by rw [hh,zero_smul])
  refine ⟨v,hv,?_,mul_left_cancel₀ ht ?_⟩
  · simp [dot,perp]
    ring
  simp only [perp,dot,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at h ⊢
  linear_combination h

variable {μ : Measure Pt} {z : Pt → Pt} {G : Gradient μ z} {I : Interface G}
  {c : Pt → ℝ} {κ : ℝ} {x : Pt}

private def project (G : Gradient μ z) (x v : Pt) :=
  (dot v (G.a.d x,G.c.d x),dot v (G.b.d x,G.d.d x))

private theorem weight_inside (hi : I.x.d x = 0) (hj : I.y.d x = 0) (a b v : Pt) :
    weight I c κ a b v x =
      κ * (|dot b (project G x v)| + |dot (perp b) (project G x v)|) := by
  have he (u : Pt) : along v (px I a u) (py I a u) x = dot u (project G x v) := by
    simp only [along,px,py,hi,hj,dot,project]
    ring
  rw [weight,he,he]
  simp [along,hi,hj]

/-- Simultaneously orient the input and output bases of a rank-one
matrix. Of the four scalar directional variations, three vanish. -/
theorem cost_inside (hi : I.x.d x = 0) (hj : I.y.d x = 0)
    (hr : G.a.d x * G.d.d x - G.b.d x * G.c.d x = 0) (c : Pt → ℝ) (κ : ℝ) :
    ∃ b v : Pt, unit b ∧ unit v ∧ cost I c κ e₁ b v x = κ * G.size x := by
  let X : Pt := (G.a.d x,G.c.d x)
  let Y : Pt := (G.b.d x,G.d.d x)
  obtain ⟨v,hv,hx,hy⟩ := shared_axis X Y (by
    change G.a.d x * G.d.d x - G.c.d x * G.b.d x = 0
    rw [mul_comm (G.c.d x)]
    exact hr)
  obtain ⟨b,hb,hu⟩ := normal_axis (project G x v)
  have hz : project G x (perp v) = 0 := Prod.ext hx hy
  have he : G.size x = |dot b (project G x v)| := by
    have ha := split_norm hv X
    have hd := split_norm hv Y
    rw [hx,zero_pow (by decide +kernel),add_zero] at ha
    rw [hy,zero_pow (by decide +kernel),add_zero] at hd
    have he : G.size x = √(norm2 (project G x v)) := by
      rw [Gradient.size,show norm2 (project G x v) = dot v X ^ 2 + dot v Y ^ 2 from
        (by change dot v X * dot v X + dot v Y * dot v Y = _; rw [sq,sq]),← ha,← hd]
      simp only [X,Y,norm2,dot]
      ring_nf
    rw [he,split_norm hb,hu,zero_pow (by decide +kernel),add_zero,Real.sqrt_sq_eq_abs]
  refine ⟨b,v,hb,hv,?_⟩
  rw [cost,weight_inside hi hj,weight_inside hi hj,hu,hz,he]
  simp [dot]

theorem cost_rim (h : I.Jump x) (c : Pt → ℝ) (κ : ℝ) :
    cost I c κ (I.phase x) e₁ (I.normal x) x = Trace.price c I x * G.size x := by
  have he (u : Pt) : px I (I.phase x) u x = 0 := by simp [px,h.ax,h.bx]
  have hf (u : Pt) : py I (I.phase x) u x = 0 := by simp [py,h.cy,h.dy]
  have hr (v : Pt) : weight I c κ (I.phase x) e₁ v x =
      price c (I.phase x) v * |along v I.x.d I.y.d x| := by
    simp only [weight]
    have hz (b : Pt) : along v (px I (I.phase x) b) (py I (I.phase x) b) x = 0 := by
      simp [along,he,hf]
    simp [hz]
  have hu : along (I.normal x) I.x.d I.y.d x = G.size x := by
    rw [along,h.first,h.second]
    have hn := h.normal
    unfold unit norm2 dot at hn
    linear_combination G.size x * hn
  have hv : along (perp (I.normal x)) I.x.d I.y.d x = 0 := by
    rw [along,h.first,h.second]
    unfold perp
    ring
  rw [cost,hr,hr,hu,hv,abs_of_pos h.size,abs_zero,mul_zero,add_zero]
  rfl

end PlanarLJ.Cap.Calibration
