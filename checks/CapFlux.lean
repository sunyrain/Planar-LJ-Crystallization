import CapFluxChecks

noncomputable section
open PlanarLJ.Analysis
namespace PlanarLJ.Cap.Flux

open Complex
open scoped ComplexConjugate

def dev (v : ℂ) : ℝ := ‖v‖^2-1

def scaled (v : ℂ) (p : ℝ) : ℂ := (p:ℂ)*v^5

def shortFlux (v : ℂ) := scaled v (P (dev v))

theorem shortFlux_neg (v : ℂ) : shortFlux (-v) = -shortFlux v := by
  simp [shortFlux,dev,scaled]
  ring

theorem shortFlux_norm (v : ℂ) : ‖shortFlux v‖ = |‖v‖^5*P (dev v)| := by
  rw [shortFlux,scaled,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_mul,abs_pow,abs_of_nonneg (norm_nonneg _),mul_comm]

theorem recover (x : ℂ) : 1+dev x = ‖x‖^2 := by unfold dev; ring

theorem fifth_re (v : ℂ) :
    2*(v^5).re = (2*v.re)^5 - 5*normSq v*(2*v.re)^3 + 5*(normSq v)^2*(2*v.re) := by
  simp only [normSq_apply,pow_succ,pow_zero,one_mul,mul_re,mul_im]
  ring

variable {x y z : ℂ}

theorem fifth_cross (h : x+y+z = 0) :
    2*((x*conj y)^5).re = cross (‖x‖^2) (‖y‖^2) (‖z‖^2) := by
  have he : z = -(x+y) := by linear_combination h
  rw [fifth_re,normSq_mul,normSq_conj,cross,he,norm_neg,← normSq_eq_norm_sq,
    ← normSq_eq_norm_sq,← normSq_eq_norm_sq,normSq_add]
  ring

theorem scaled_cross (h : x+y+z = 0) (p q : ℝ) :
    2*(scaled x p * conj (scaled y q)).re = cross (‖x‖^2) (‖y‖^2) (‖z‖^2)*p*q := by
  have he : scaled x p * conj (scaled y q) = (p:ℂ) * ((q:ℂ) * (x*conj y)^5) := by
    rw [scaled,scaled,map_mul,map_pow,conj_ofReal,mul_pow]
    ring
  rw [he,re_ofReal_mul,re_ofReal_mul,← fifth_cross h]
  ring

theorem scaled_norm (v : ℂ) (p : ℝ) : normSq (scaled v p) = (‖v‖^2)^5*p^2 := by
  rw [scaled,normSq_mul,normSq_ofReal,map_pow,normSq_eq_norm_sq]
  ring

theorem pair_norm (h : x+y+z = 0) :
    normSq (shortFlux x + shortFlux y) = pairValue (dev x) (dev y) ‖z‖ := by
  rw [shortFlux,shortFlux,normSq_add,scaled_norm,scaled_norm,scaled_cross h,pairValue,
    recover,recover]

theorem triple_norm (h : x+y+z = 0) :
    ‖shortFlux x + shortFlux y + shortFlux z‖^2 = tripleValue (dev x) (dev y) (dev z) := by
  have hz : y+z+x = 0 := by linear_combination h
  have hx : x+z+y = 0 := by linear_combination h
  rw [← Complex.normSq_eq_norm_sq,normSq_add,pair_norm h,add_mul,Complex.add_re,mul_add,
    shortFlux,shortFlux,shortFlux,scaled_norm,scaled_cross hx,scaled_cross hz,
    pairValue,tripleValue,recover,recover,recover]
  rw [show cross (‖x‖^2) (‖z‖^2) (‖y‖^2) = cross (‖z‖^2) (‖x‖^2) (‖y‖^2) by
    rw [cross,cross,sub_right_comm,mul_comm (‖x‖^2)]]
  ring

theorem ear_norm (h : x+y+z = 0) (hp : 0 < ‖z‖) :
    ‖shortFlux x + shortFlux y - (z/(‖z‖:ℂ))^5‖^2 = pairValue (dev x) (dev y) ‖z‖ + 1 -
      (cross (1+dev x) (‖z‖^2) (1+dev y)*P (dev x)+
       cross (1+dev y) (‖z‖^2) (1+dev x)*P (dev y))/‖z‖^5 := by
  have hz : y+z+x = 0 := by linear_combination h
  have hx : x+z+y = 0 := by linear_combination h
  have hu : normSq ((z/(‖z‖:ℂ))^5) = 1 := by
    rw [normSq_eq_norm_sq,norm_pow,norm_div,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hp,div_self hp.ne',one_pow,one_pow]
  have he : (z/(‖z‖:ℂ))^5 = scaled z (1/‖z‖^5) := by
    rw [scaled,ofReal_div,ofReal_one,ofReal_pow,div_pow]
    ring
  rw [← Complex.normSq_eq_norm_sq,normSq_sub,pair_norm h,hu,he,add_mul,Complex.add_re,mul_add,
    shortFlux,shortFlux,scaled_cross hx,scaled_cross hz,recover,recover]
  ring

/-- The closed window is intentional. The witnesses at either endpoint
remain available when assigning that endpoint to the adjacent interval. -/
abbrev Short (x : ℂ) := ‖x‖ ∈ Set.Icc (855/1000:ℝ) (112/100)

theorem dev_small (hx : Short x) : |dev x| ≤ 27/100 := by
  obtain ⟨hl,hr⟩ := hx
  unfold dev
  exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩

theorem short_price (hx : Short x) : W (dev x) ≤ 26/9*score ‖x‖ :=
  (short_bounds hx.1 hx.2).2

/-- The unsigned cap and the linear estimate that cuts off an isolated
ear at length 2.10. The middle-edge companion is `scalar_middle`. -/
theorem scalar_short (hx : Short x) :
    ‖shortFlux x‖ - 26/9*score ‖x‖ ≤ min (10284/10000) (111/10-10*‖x‖) := by
  rw [shortFlux_norm]
  exact (short_bounds hx.1 hx.2).1

theorem three_ordered (h : x+y+z = 0) (hx : Short x) (hy : Short y) (hz : Short z)
    (hxy : |dev y| ≤ |dev x|) (hxz : |dev z| ≤ |dev x|) :
    ‖shortFlux x + shortFlux y + shortFlux z‖ ≤
      26/9*(score ‖x‖ + score ‖y‖ + score ‖z‖) := by
  apply le_trans (b := W (dev x) + W (dev y) + W (dev z))
  · apply le_of_sq_le_sq _ (add_nonneg (add_nonneg (W_nonneg _) (W_nonneg _)) (W_nonneg _))
    rw [triple_norm h]
    exact tri_ordered (dev_small hx) hxy hxz
  rw [mul_add,mul_add]
  exact add_le_add (add_le_add (short_price hx) (short_price hy)) (short_price hz)

/-- All three edges carry the short-edge value. -/
theorem three_short (h : x+y+z = 0) (hx : Short x) (hy : Short y) (hz : Short z) :
    ‖shortFlux x + shortFlux y + shortFlux z‖ ≤
      26/9*(score ‖x‖ + score ‖y‖ + score ‖z‖) := by
  have ht (hxz : |dev x| ≤ |dev z|) (hyz : |dev y| ≤ |dev z|) :=
    three_ordered (x:=z) (y:=x) (z:=y) (by linear_combination h) hz hx hy hxz hyz
  rcases le_total |dev y| |dev x| with hxy|hyx
  · rcases le_total |dev z| |dev x| with hxz|hzx
    · exact three_ordered h hx hy hz hxy hxz
    · simpa only [add_assoc,add_left_comm,add_comm] using ht hzx (hxy.trans hzx)
  rcases le_total |dev z| |dev y| with hyz|hzy
  · simpa only [add_assoc,add_left_comm,add_comm] using
      three_ordered (x:=y) (y:=x) (z:=z) (by linear_combination h) hy hx hz hyx hyz
  · simpa only [add_assoc,add_left_comm,add_comm] using ht (hyx.trans hzy) hzy

/-- A middle edge carries zero. -/
theorem two_middle (h : x+y+z = 0) (hx : Short x) (hy : Short y)
    (hl : 112/100 ≤ ‖z‖) (hr : ‖z‖ ≤ 131/100) :
    ‖shortFlux x + shortFlux y‖ ≤ 26/9*(score ‖x‖ + score ‖y‖ + score ‖z‖) := by
  obtain ⟨hcost,hpos⟩ := scalar_middle hl hr
  apply le_trans (b := 5/2*‖z‖-11/5 + W (dev x) + W (dev y))
  · apply le_of_sq_le_sq _ (add_nonneg (add_nonneg (by linarith) (W_nonneg _)) (W_nonneg _))
    rw [← Complex.normSq_eq_norm_sq,pair_norm h]
    exact mixed_middle (dev_small hx) (dev_small hy) hl hr
  linarith only [hcost,short_price hx,short_price hy]

/-- The prescribed odd value on a long edge shared by two ears. -/
theorem double_ear (h : x+y+z = 0) (hx : Short x) (hy : Short y)
    (hl : 131/100 ≤ ‖z‖) (hr : ‖z‖ ≤ 1584/1000) :
    ‖shortFlux x + shortFlux y - (z/(‖z‖:ℂ))^5‖ ≤
      26/9*(score ‖x‖ + score ‖y‖ + score ‖z‖) := by
  have hp : 0 < ‖z‖ := by linarith
  apply le_trans (b := 257/200 + W (dev x) + W (dev y))
  · apply le_of_sq_le_sq _ (add_nonneg (add_nonneg (by norm_num) (W_nonneg _)) (W_nonneg _))
    rw [ear_norm h hp,sub_le_comm,le_div_iff₀ (pow_pos hp 5)]
    linarith only [mixed_ear (dev_small hx) (dev_small hy) hl hr]
  rw [show score ‖z‖ = 445/1000 by rw [score,if_neg hl.not_gt,Dcost]]
  linarith only [short_price hx,short_price hy]

end PlanarLJ.Cap.Flux
