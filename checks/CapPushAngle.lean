import CapLayers
import CapFlux
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Push

open Real

/-- An angle is measured in units of π. The opposite side is the
third length. This form of the cosine rule includes degenerate limits. -/
def Angle (a b c α : ℝ) : Prop :=
  α ∈ Set.Icc (0:ℝ) 1 ∧ c^2 = a^2 + b^2 - 2*a*b*cos (π*α)

/-- Signed coefficient at a corner, before transporting it. -/
def corner (α u v : ℝ) := 3*Dcost/2*α + (u+v-2*Dcost)/4

private theorem large_sine {x : ℝ} (hl : π/6 ≤ x) (hu : x ≤ 2*π/3) :
    1/2 ≤ sin x := by
  have h (t : ℝ) (ht : π/6 ≤ t) (he : t ≤ π/2) : 1/2 ≤ sin t := by
    rw [← sin_pi_div_six]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) he ht
  rcases le_total x (π/2) with hx|hx
  · exact h x hl hx
  rw [← sin_pi_sub x]
  exact h _ (by linarith [pi_pos]) (by linarith)

private theorem small_sine {x : ℝ} (hx : |x| ≤ π/2) :
    2/π * |x| ≤ |sin x| := by
  have h := mul_le_sin (abs_nonneg _) hx
  rcases le_total 0 x with hl|hl
  · rw [abs_of_nonneg hl] at h ⊢
    exact h.trans (le_abs_self _)
  rw [abs_of_nonpos hl,sin_neg] at h
  rw [abs_of_nonpos hl]
  exact h.trans (neg_le_abs _)

/-- A secant estimate at π/3 avoids differentiating arccos at
the endpoints. No shape lower bound is needed here. -/
theorem angle_secant {α : ℝ} (ha : α ∈ Set.Icc (0:ℝ) 1) :
    |α-1/3| ≤ |cos (π*α)-1/2| := by
  have hi := mul_nonneg pi_pos.le ha.1
  have hj := mul_le_mul_of_nonneg_left ha.2 pi_pos.le
  have hs := large_sine (x := (π*α+π/3)/2) (by linarith [pi_pos]) (by linarith)
  have ht := small_sine (x := (π*α-π/3)/2) (abs_le.mpr ⟨by linarith [pi_pos],
    by linarith [pi_pos]⟩)
  rw [show (π*α-π/3)/2 = (π/2)*(α-1/3) by ring,abs_mul,abs_of_pos (by positivity : 0 < π/2),
    ← mul_assoc,show 2/π*(π/2) = 1 by field_simp,one_mul] at ht
  rw [← cos_pi_div_three,cos_sub_cos,abs_mul,abs_mul,abs_neg,
    abs_of_pos (by norm_num : (0:ℝ) < 2),abs_of_pos (by linarith : 0 < sin ((π*α+π/3)/2))]
  rw [← show (π*α-π/3)/2 = (π/2)*(α-1/3) by ring] at ht
  exact ht.trans (le_mul_of_one_le_left (abs_nonneg _) (by linarith))

private theorem score_small {a m : ℝ} (ha : 0 < a) (hw : Flux.score a ≤ 2*m)
    (hm : m < 1/100) : 4/5 ≤ a ∧ a ≤ 2 ∧ |a-1| ≤ 2*√m := by
  have hs : a < 131/100 := by
    by_contra hh
    rw [Flux.score,if_neg hh,Dcost] at hw
    linarith
  have h8 : a^8 ≤ 32 := (pow_le_pow_left₀ ha.le hs.le 8).trans (by norm_num)
  have hu : (a-1)^2 ≤ Flux.score a := by
    rw [Flux.score,if_pos hs,← mul_div_assoc,le_div_iff₀ (by positivity)]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (h8.trans (by split <;> norm_num)) (sq_nonneg _)
  have he := hu.trans hw
  have hp : 0 ≤ m := by linarith only [he,sq_nonneg (a-1)]
  exact ⟨by nlinarith only [he,hm],by linarith,
    abs_le_of_sq_le_sq (by rw [mul_pow,sq_sqrt hp]; linarith only [he,hp]) (by positivity)⟩

private theorem product_error {a b m : ℝ} (ha : 0 ≤ a) (hu : a ≤ 2)
    (hl : |a-1| ≤ 2*√m) (hr : |b-1| ≤ 2*√m) : |a*b-1| ≤ 6*√m := by
  rw [show a*b-1 = a*(b-1)+(a-1) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg ha]
  linarith only [hl,mul_le_mul hu hr (abs_nonneg _) (by norm_num)]

/-- The estimate covers every triangle, even a thin one. Cheap
triangles control angle by strain. An expensive one pays for itself. -/
theorem corner_bound {a b c α m : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (he : Angle a b c α)
    (hm : m = (Flux.score a + Flux.score b + Flux.score c)/2) :
    |corner α (Flux.score a) (Flux.score b)| ≤ 100*(m + √m) := by
  have hx := Flux.score_nonneg a
  have hy := Flux.score_nonneg b
  have hz := Flux.score_nonneg c
  have hp : 0 ≤ m := by linarith
  have ht := sqrt_nonneg m
  rcases le_or_gt (1/100) m with h|h
  · rw [corner,Dcost,abs_le]
    constructor <;> linarith only [he.1.1,he.1.2,hx,hy,hz,h,hm,ht]
  obtain ⟨la,ua,ea⟩ := score_small ha (by linarith : Flux.score a ≤ 2*m) h
  obtain ⟨lb,ub,eb⟩ := score_small hb (by linarith : Flux.score b ≤ 2*m) h
  obtain ⟨_,uc,ec⟩ := score_small hc (by linarith : Flux.score c ≤ 2*m) h
  have hprod : 1 ≤ 2*a*b := by nlinarith only [la,lb]
  have hf : |cos (π*α)-1/2| ≤ 24*√m := by
    apply le_trans (le_mul_of_one_le_left (abs_nonneg _) hprod)
    rw [← abs_of_pos (by positivity : 0 < 2*a*b),← abs_mul,abs_le]
    obtain ⟨a₁,a₂⟩ := abs_le.mp (product_error ha.le ua ea ea)
    obtain ⟨b₁,b₂⟩ := abs_le.mp (product_error hb.le ub eb eb)
    obtain ⟨c₁,c₂⟩ := abs_le.mp (product_error hc.le uc ec ec)
    obtain ⟨d₁,d₂⟩ := abs_le.mp (product_error ha.le ua ea eb)
    constructor <;> linarith only [a₁,a₂,b₁,b₂,c₁,c₂,d₁,d₂,he.2]
  obtain ⟨e₁,e₂⟩ := abs_le.mp ((angle_secant he.1).trans hf)
  rw [corner,Dcost,abs_le]
  constructor <;> linarith only [hx,hy,hz,hm,hp,ht,e₁,e₂]

end PlanarLJ.Cap.Push
