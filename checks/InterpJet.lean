import InterpNodeData
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

namespace Interpolation

/-- Value and slope coordinates before the exponential row weight.
They are encoded without a division so the rules are linear. -/
structure DataAt (n : ℤ) (f : ℝ → ℝ) (a b : ℝ) : Prop where
  val : f n = Q n * a
  slope : HasDerivAt f (Q n * (Δ n * a + b)) (n:ℝ)

def sample (n : ℤ) (v : ℝ) (f : ℝ → ℝ) (d : Bool) :=
  Real.exp (Real.pi*v*n)/Q n *
    if d then deriv f n + (Real.pi*v-Δ n)*f n else f n

def damp (k s : ℝ) := Real.exp (-Real.pi*k*s)

/-- Rectangular coefficient of the fast repetition, including the slope correction. -/
def transport (n : ℤ) (k v a b : ℝ) (d : Bool) :=
  Real.exp (Real.pi*(v-k)*n) * if d then b + Real.pi*(v-k)*a else a

theorem transport_same (n : ℤ) (v a b : ℝ) (d : Bool) :
    transport n v v a b d = if d then b else a := by simp [transport]

theorem transport_zero (n : ℤ) (k v : ℝ) (d : Bool) : transport n k v 0 0 d = 0 := by
  simp [transport]

theorem transport_add (n : ℤ) (k v a b a' b' : ℝ) (d : Bool) :
    transport n k v (a+a') (b+b') d = transport n k v a b d + transport n k v a' b' d := by
  cases d <;> simp [transport] <;> ring

theorem transport_scale (n : ℤ) (k v t a b : ℝ) (d : Bool) :
    transport n k v (t*a) (t*b) d = t * transport n k v a b d := by
  cases d <;> simp [transport] <;> ring

theorem damp_diff (k s : ℝ) :
    HasDerivAt (damp k) (damp k s * (-Real.pi*k)) s := by
  simpa only [mul_one] using ((hasDerivAt_id' s).const_mul (-Real.pi*k)).exp

namespace DataAt

variable {n : ℤ} {f g : ℝ → ℝ} {a b c e : ℝ}

theorem zero (hv : f n = 0) (hd : HasDerivAt f 0 (n:ℝ)) : DataAt n f 0 0 :=
  ⟨by simpa using hv,by simpa using hd⟩

theorem add (h : DataAt n f a b) (g' : DataAt n g c e) :
    DataAt n (fun s => f s + g s) (a+c) (b+e) := by
  refine ⟨?_,(h.slope.add g'.slope).congr_deriv ?_⟩
  · rw [h.val,g'.val]; ring
  ring

theorem scale (h : DataAt n f a b) (r : ℝ) :
    DataAt n (fun s => r * f s) (r*a) (r*b) := by
  refine ⟨?_,(h.slope.const_mul r).congr_deriv ?_⟩
  · rw [h.val]; ring
  ring

theorem sum {ι : Type} (I : Finset ι) (F : ι → ℝ → ℝ) (x y : ι → ℝ)
    (h : ∀ i ∈ I, DataAt n (F i) (x i) (y i)) :
    DataAt n (fun t => ∑ i ∈ I, F i t) (∑ i ∈ I, x i) (∑ i ∈ I, y i) := by
  constructor
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i hi => (h i hi).val)
  · simp_rw [Finset.mul_sum,← Finset.sum_add_distrib]
    rw [Finset.mul_sum]
    exact HasDerivAt.fun_sum (fun i hi => (h i hi).slope)

theorem damped (h : DataAt n f a b) (k : ℝ) :
    DataAt n (fun s => damp k s * f s)
      (damp k n * a) (damp k n * (b-Real.pi*k*a)) := by
  refine ⟨?_,((damp_diff k n).fun_mul h.slope).congr_deriv ?_⟩ <;> rw [h.val] <;> ring

theorem measured (h : DataAt n f a b) (v : ℝ) (d : Bool) :
    sample n v f d = transport n 0 v a b d := by
  have hq := (q_pos n).ne'
  cases d <;> simp only [sample,transport,sub_zero,h.val,h.slope.deriv,Bool.false_eq_true,
    if_neg,not_false_eq_true,if_true] <;> field_simp
  ring

theorem read (h : DataAt n f a b) (k v : ℝ) (d : Bool) :
    sample n v (fun s => damp k s * f s) d = transport n k v a b d := by
  rw [(h.damped k).measured]
  unfold damp transport
  rw [sub_zero,show Real.pi*(v-k)*n = Real.pi*v*n + -Real.pi*k*n by ring,Real.exp_add]
  cases d <;> simp only [Bool.false_eq_true,if_false,if_true] <;> ring

end DataAt

variable {n : ℤ} {f g : ℝ → ℝ}

theorem sample_add (v : ℝ) (d : Bool) (hf : DifferentiableAt ℝ f (n:ℝ))
    (hg : DifferentiableAt ℝ g (n:ℝ)) :
    sample n v (fun s => f s + g s) d = sample n v f d + sample n v g d := by
  cases d <;> simp [sample,deriv_fun_add hf hg] <;> ring

theorem sample_sub (v : ℝ) (d : Bool) (hf : DifferentiableAt ℝ f (n:ℝ))
    (hg : DifferentiableAt ℝ g (n:ℝ)) :
    sample n v (fun s => f s - g s) d = sample n v f d - sample n v g d := by
  cases d <;> simp [sample,deriv_fun_sub hf hg] <;> ring

theorem sample_mul (v t : ℝ) (d : Bool) (hf : DifferentiableAt ℝ f (n:ℝ)) :
    sample n v (fun s => t * f s) d = t * sample n v f d := by
  cases d <;> simp [sample,deriv_const_mul t hf] <;> ring

theorem double_zero {v : ℝ} (hf : DifferentiableAt ℝ f (n:ℝ))
    (he : ∀ d, sample n v f d = 0) : f n = 0 ∧ HasDerivAt f 0 (n:ℝ) := by
  have hp := div_pos (Real.exp_pos (Real.pi*v*n)) (q_pos n)
  have hv : f n = 0 := (mul_eq_zero.mp (he false)).resolve_left hp.ne'
  have hd : deriv f n + (Real.pi*v-Δ n)*f n = 0 :=
    (mul_eq_zero.mp (he true)).resolve_left hp.ne'
  rw [hv,mul_zero,add_zero] at hd
  exact ⟨hv,hd ▸ hf.hasDerivAt⟩

end Interpolation

end PlanarLJ.Spectral
