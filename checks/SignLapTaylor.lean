import SignModel
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

namespace Interpolation

namespace Horner

/-- Divided powers in the moving expansion centre t. -/
def mon (s : ℝ) (n : ℕ) (t : ℝ) := (s-t)^n / n.factorial

theorem mon_step (s : ℝ) (n : ℕ) (t : ℝ) :
    mon s (n+1) t = (s-t)/↑(n+1:ℕ) * mon s n t := by
  rw [mon,mon,Nat.factorial_succ,Nat.cast_mul,pow_succ,div_mul_div_comm,mul_comm (s-t)]

theorem mon_diff (s : ℝ) (n : ℕ) (t : ℝ) :
    HasDerivAt (mon s (n+1)) (-mon s n t) t := by
  have hd := (((hasDerivAt_id' t).const_sub s).pow (n+1)).div_const (↑(n+1).factorial : ℝ)
  apply hd.congr_deriv
  rw [mon,Nat.factorial_succ,Nat.cast_mul,Nat.add_sub_cancel]
  field_simp

def partialSum (p : ℕ → ℝ → ℝ) (s : ℝ) (d : ℕ) (t : ℝ) :=
  ∑ i ∈ Finset.range d, p i t * mon s i t

variable {p : ℕ → ℝ → ℝ} {s c : ℝ}

theorem partial_self (p : ℕ → ℝ → ℝ) (s : ℝ) (n : ℕ) :
    partialSum p s (n+1) s = p 0 s := by
  rw [partialSum,Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos n))]
  · simp [mon]
  intro i _ hi
  simp [mon,zero_pow hi]

theorem partial_diff (hp : ∀ j t, 0 < t → HasDerivAt (p j) (p (j+1) t) t)
    (s : ℝ) (n : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (partialSum p s (n+1)) (p (n+1) t * mon s n t) t := by
  induction n with
  | zero =>
    simpa [show partialSum p s 1 = p 0 by funext x; simp [partialSum,mon],mon] using hp 0 t ht
  | succ n ih =>
    have he : partialSum p s (n+1+1) = fun u => partialSum p s (n+1) u +
        p (n+1) u * mon s (n+1) u := by
      funext u
      rw [partialSum,Finset.sum_range_succ,partialSum]
    rw [he]
    apply (ih.fun_add ((hp (n+1) t ht).fun_mul (mon_diff s n t))).congr_deriv
    ring

/-- Cauchy's mean value theorem, with the endpoints ordered only for
that invocation. The very same remainder works to either side of c. -/
theorem remainder (hc : 0 < c) (hs : 0 < s)
    (hp : ∀ j t, 0 < t → HasDerivAt (p j) (p (j+1) t) t) (n : ℕ) :
    ∃ t ∈ Set.uIcc c s, p 0 s = partialSum p s (n+1) c + p (n+1) t * mon s (n+1) c := by
  by_cases he : c = s
  · subst c
    exact ⟨s,Set.left_mem_uIcc,by rw [partial_self]; simp [mon]⟩
  have hlt : min c s < max c s := by
    rcases lt_or_gt_of_ne he with h|h
    · rwa [min_eq_left h.le,max_eq_right h.le]
    rwa [min_eq_right h.le,max_eq_left h.le]
  have hF (t : ℝ) (ht : t ∈ Set.Icc (min c s) (max c s)) :=
    partial_diff hp s n ((lt_min hc hs).trans_le ht.1)
  obtain ⟨t,ht,h⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
    (partialSum p s (n+1)) (fun u => p (n+1) u * mon s n u) hlt
    (fun t ht => (hF t ht).continuousAt.continuousWithinAt)
    (fun t ht => hF t (Set.Ioo_subset_Icc_self ht))
    (mon s (n+1)) (fun u => -mon s n u)
    (fun t _ => (mon_diff s n t).continuousAt.continuousWithinAt)
    (fun t _ => mon_diff s n t)
  refine ⟨t, Set.Ioo_subset_Icc_self ht, ?_⟩
  have hne : s ≠ t := by
    rintro rfl
    rcases lt_or_gt_of_ne he with h|h
    · exact (lt_irrefl _) (by simpa only [max_eq_right h.le] using ht.2)
    exact (lt_irrefl _) (by simpa only [min_eq_right h.le] using ht.1)
  have hm : mon s n t ≠ 0 := div_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr hne)) (by positivity)
  apply mul_right_cancel₀ hm
  have hz : mon s (n+1) s = 0 := by simp [mon]
  rcases lt_or_gt_of_ne he with hcs|hcs
  · rw [min_eq_left hcs.le,max_eq_right hcs.le,hz,partial_self] at h
    linear_combination h
  rw [min_eq_right hcs.le,max_eq_left hcs.le,hz,partial_self] at h
  linear_combination -h

def run (coeff : ℕ → BallR) (dx : BallR) : ℕ → BallR → BallR
  | 0,r => r
  | j+1,r => run coeff dx j ((coeff j).add (dx.mul (r.divNat (j+1))))

theorem run_ok {coeff : ℕ → BallR} {dx : BallR} {d : ℕ}
    (ha : ∀ i < d, (coeff i).Holds (p i c)) (hx : dx.Holds (s-c))
    {r : BallR} {u : ℝ} (hu : r.Holds u) :
    (run coeff dx d r).Holds (partialSum p s d c + u * mon s d c) := by
  induction d generalizing r u with
  | zero => simpa [run,partialSum,mon] using hu
  | succ j ih =>
    have ht := ih (fun i hi => ha i (hi.trans j.lt_succ_self))
      ((ha j j.lt_succ_self).add (hx.mul (hu.divNat j.succ_pos)))
    rw [run,partialSum,Finset.sum_range_succ,mon_step]
    unfold partialSum at ht
    convert ht using 1
    ring

end Horner

/-- The last interval represents the unknown d-th derivative at a point of
the segment. Divide by d through 1 while inserting lower derivatives. -/
def taylorB (coeff : ℕ → BallR) (rem : BallR) (d : ℕ) (dx : BallR) : BallR :=
  Horner.run coeff dx d ⟨0,rem.mag⟩

theorem taylorB_ok {p : ℕ → ℝ → ℝ} {c s : ℝ} {coeff : ℕ → BallR}
    {rem dx : BallR} {d : ℕ}
    (hc : 0 < c) (hs : 0 < s) (hd : 0 < d)
    (hp : ∀ j t, 0 < t → HasDerivAt (p j) (p (j+1) t) t)
    (ha : ∀ i < d, (coeff i).Holds (p i c))
    (hr : ∀ t ∈ Set.uIcc c s, |p d t| ≤ BallR.grid rem.mag)
    (hx : dx.Holds (s-c)) : (taylorB coeff rem d dx).Holds (p 0 s) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  obtain ⟨t,ht,he⟩ := Horner.remainder hc hs hp n
  rw [he]
  apply Horner.run_ok ha hx
  rw [BallR.Holds,Int.cast_zero,sub_zero,abs_mul,abs_of_pos BallR.positive]
  exact (le_div_iff₀ BallR.positive).mp (hr t ht)

end Interpolation

end PlanarLJ.Spectral
