import NumGrid
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

namespace Interpolation

def freqB (j : ℤ) := (BallR.exactInt j).divNat 18
def paramB (k : BallR) (t : BallR) : BallC := ⟨k,t.neg⟩
def ampB (z : BallC) := (BallC.smul βB z).inv
def partnerB (z : BallC) := (BallC.smul (squareB βB) z).inv
def rateB (v : BallR) (z : BallC) := BallC.smul πB ((BallC.real v).sub z)
def argB (n : ℤ) (z : BallC) := BallC.smul (BallR.exactInt n) z
def sampleB (n : ℤ) (d : Bool) (z : BallC) :=
  let v := BallC.smul (qB n).inv (argB n z).exp
  if d then v.mul (z.sub (BallC.real (deltaB n))) else v

def dualB (n : ℤ) (v : BallR) (d : Bool) (k t : BallR) :=
  let z := paramB k t
  (ampB z).mul (sampleB n d (rateB v (partnerB z)))

theorem freq_ok (j : ℤ) : (freqB j).Holds (gridFreq j) := by
  simpa only [Nat.cast_ofNat] using (BallR.int j).divNat (by decide : 0 < 18)

variable {B : Bulk ℝ} {a b : BallR} {k t : ℝ} {p : BallC} {z : ℂ}

theorem param_ok (hk : a.Holds k) (ht : b.Holds t) :
    (paramB a b).Holds (k-Complex.I*t) := by
  constructor
  · simp; exact hk
  simp
  exact ht.neg

def paramSafe (p : BallC) :=
  (BallC.smul βB p).normSq.apart && (BallC.smul (squareB βB) p).normSq.apart

theorem amp_ok (hb : B.correct) (hp : p.Holds z) (he : paramSafe p = true) :
    (ampB p).Holds (1/(B.b*z)) := by
  rw [one_div]
  exact (hp.smul (beta_ok hb)).inv (Bool.and_eq_true_iff.mp he).1

theorem partner_ok (hb : B.correct) (hp : p.Holds z) (he : paramSafe p = true) :
    (partnerB p).Holds (partner B.b z) := by
  rw [partner,one_div,← Complex.ofReal_pow]
  exact (hp.smul (square_ok (beta_ok hb))).inv (Bool.and_eq_true_iff.mp he).2

theorem rate_ok (hk : a.Holds k) (hp : p.Holds z) :
    (rateB a p).Holds (↑Real.pi*(k-z)) :=
  ((BallC.ofReal hk).sub hp).smul pi_ok

theorem arg_ok (n : ℤ) (hp : p.Holds z) : (argB n p).Holds (z*n) := by
  rw [mul_comm,← Complex.ofReal_intCast]
  exact hp.smul (BallR.int _)

def nodeSafe (n : ℤ) :=
  (qB n).apart && (indices.erase (n%36)).all (fun j => (nodeB n j).im.apart)

theorem node_safe {n : ℤ} (hm : Mark n) (he : nodeSafe n = true) :
    (qB n).apart = true ∧ (deltaB n).Holds (Δ n) := by
  obtain ⟨hq,hd⟩ := Bool.and_eq_true_iff.mp he
  refine ⟨hq,deltaB_ok hm fun j hj => List.all_eq_true.mp hd _ ?_⟩
  rwa [← List.mem_toFinset,indices_erase hm]

theorem sample_ok {n : ℤ} (hm : Mark n) (he : nodeSafe n = true) (d : Bool)
    (hp : p.Holds (↑Real.pi*(k-z))) (hs : (argB n p).safe = true) :
    (sampleB n d p).Holds (evalAt n k d z) := by
  obtain ⟨hq,hd⟩ := node_safe hm he
  have hh := ((arg_ok n hp).checked hs).smul ((qB_ok hm).inv hq)
  rw [Complex.ofReal_inv,inv_mul_eq_div] at hh
  cases d
  · simp only [evalAt,Bool.false_eq_true,if_false,mul_one]; exact hh
  exact hh.mul (hp.sub (BallC.ofReal hd))

def dualSafe (n : ℤ) (v k t : BallR) :=
  paramSafe (paramB k t) && (argB n (rateB v (partnerB (paramB k t)))).safe

theorem dual_ok {n : ℤ} (hm : Mark n) (he : nodeSafe n = true) (hb : B.correct)
    (hk : a.Holds k) (ht : b.Holds t) {w : BallR} {v : ℝ} (hv : w.Holds v) (d : Bool)
    (hs : dualSafe n w a b = true) :
    (dualB n w d a b).Holds (dualAt n v d B.b k t) := by
  obtain ⟨hs,ha⟩ := Bool.and_eq_true_iff.mp hs
  have hp := param_ok hk ht
  exact (amp_ok hb hp hs).mul (sample_ok hm he d (rate_ok hv (partner_ok hb hp hs)) ha)

end Interpolation

end PlanarLJ.Spectral
