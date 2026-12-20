import InterpBand
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

namespace Interpolation

def weightCost (A L : ℝ) (a : ℤ) := (1+|Δ a|+L)*A/Q a

variable {B : Bulk ℝ} {k v lo hi A L r t : ℝ}

theorem BandBound.pos (h : BandBound B.b k v lo hi A L r) : 0 < r :=
  (Real.exp_pos _).trans_le h.step

theorem BandBound.pair (hb : B.correct) (hk : 0 < k) (hv : 0 ≤ 4/3-2*k*v)
    (ht : |lo| ≤ |t| ∧ |t| ≤ |hi|) (h : BandBound B.b k v lo hi A L r)
    (n : ℤ) (hn : 0 ≤ n) :
    ‖dualAt n v false B.b k t‖ + ‖dualAt n v true B.b k t‖ ≤
      weightCost A L (n%36)*r^n.toNat := by
  obtain ⟨ha,hl,hr⟩ := h.complex hb hk hv ht
  let z := (Real.pi:ℂ)*(v-partner B.b (k-Complex.I*t))
  let m := ‖1/((B.b:ℂ)*(k-Complex.I*t))‖
  have hm : 0 ≤ m := norm_nonneg _
  have hn' : ‖z - ↑(Δ n)‖ ≤ L+|Δ n| := by
    apply (norm_sub_le _ _).trans
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact add_le_add_right hl _
  have hx : ‖Complex.exp (z*n)‖ ≤ r^n.toNat := by
    rw [Complex.norm_exp,← Complex.ofReal_intCast,Complex.re_mul_ofReal,mul_comm,
      show (n:ℝ) = (n.toNat:ℝ) by rw [← Int.cast_natCast,Int.toNat_of_nonneg hn],
      Real.exp_nat_mul]
    rw [show z.re = drift B.b k v t from weighted_re _ _ _ _]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hr _
  have hq := q_pos n
  have he := (Real.sqrt_nonneg _).trans h.rate
  have he' : 0 ≤ 1+(L+|Δ n|) := by positivity
  have ha' : 0 ≤ A := hm.trans ha
  rw [weightCost,← (node_period n).1,← (node_period n).2]
  simp only [dualAt,evalAt,Bool.false_eq_true,if_false,if_true,mul_one,norm_mul,
    norm_div,Complex.norm_of_nonneg hq.le]
  rw [show ‖(1:ℂ)‖ / (‖(B.b:ℂ)‖*‖(k:ℂ)-Complex.I*t‖) = m by
    unfold m; rw [norm_div,norm_mul]]
  change m*(‖Complex.exp (z*n)‖/Q n) +
    m*(‖Complex.exp (z*n)‖/Q n * ‖z - ↑(Δ n)‖) ≤ _
  calc
    _ = (1+‖z - ↑(Δ n)‖)*m*‖Complex.exp (z*n)‖/Q n := by ring
    _ ≤ (1+(L+|Δ n|))*A*r^n.toNat/Q n := by gcongr
    _ = _ := by ring

def Rows.atFreq {ι : Type} (R : Rows ι) (β k t : ℝ) :=
  R.read (fun n d => dualAt n R.weight d β k t)

theorem BandBound.finite (hb : B.correct) (hk : 0 < k) (hv : 0 ≤ 4/3-2*k*0.54)
    (ht : |lo| ≤ |t| ∧ |t| ≤ |hi|) (h : BandBound B.b k 0.54 lo hi A L r) :
    Column (finiteRows.atFreq B.b k t) (finiteCost (weightCost A L) r) :=
  finite_column (fun n _ hn => h.pair hb hk hv ht n (by omega))

theorem BandBound.tail (hb : B.correct) (hk : 0 < k) (hv : 0 ≤ 4/3-2*k*0.34)
    (ht : |lo| ≤ |t| ∧ |t| ≤ |hi|) (h : BandBound B.b k 0.34 lo hi A L r) :
    Column (tailRows.atFreq B.b k t) (tailCost (weightCost A L) r) :=
  tail_column h.pos.le h.decay (fun n _ hn => h.pair hb hk hv ht n (by omega))

end Interpolation

end PlanarLJ.Spectral
