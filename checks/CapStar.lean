import LocalEnergy
import SelectionThree
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap

open PlanarLJ.LocalEnergy
open scoped Classical

/-- Cut the polar order on the ray n. Put the opposite ray in the
second half. A forward pair is either ordered within one half-circle,
or crosses from the first half to the second. -/
def firstHalf (n x : Pt) : Prop :=
  0 < cross n x ∨ (cross n x = 0 ∧ 0 < dot x n)

def forward (n x y : Pt) : Prop :=
  (firstHalf n x ∧ firstHalf n y ∧ 0 < cross x y) ∨
  (firstHalf n x ∧ ¬firstHalf n y) ∨
  (¬firstHalf n x ∧ ¬firstHalf n y ∧ 0 < cross x y)

private def height (n x : Pt) :=
  if firstHalf n x then 102/100 + dot x n else -(102/100 + dot x n)

private theorem abs_bound {n x : Pt} (hn : unit n) (hx : norm2 x ≤ (102/100:ℝ)^2) :
    |dot x n| ≤ 102/100 := by
  have h := frame hn x origin
  simp only [origin,d2,csub,norm2,cross,dot,mul_zero,zero_mul,zero_add,sub_zero] at h hx ⊢
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (n.1*x.2 - n.2*x.1)]

private theorem exposed {x y : Pt} (hx : (98/100:ℝ)^2 ≤ norm2 x)
    (hy : norm2 y ≤ (102/100:ℝ)^2) (hd : (855/1000:ℝ)^2 ≤ d2 x y) :
    0 ≤ norm2 x - dot x y := by
  apply sub_nonneg.mpr
  exact (exposed_neighbor hx hy hd (by simp only [norm2,dot,d2,csub]; ring)).le

/-- The projection is monotone inside each half, by exposure alone.
The jump between halves costs nothing with the signed height. -/
private theorem forward_bound {n x y : Pt} (hf : forward n x y)
    (hx : |dot x n| ≤ 102/100) (hy : |dot y n| ≤ 102/100)
    (hxy : 0 ≤ norm2 x - dot x y) (hyx : 0 ≤ norm2 y - dot y x) :
    |dot x n - dot y n| ≤ height n x - height n y := by
  have eq : cross x y * (dot x n - dot y n) =
      cross n y * (norm2 x - dot x y) + cross n x * (norm2 y - dot y x) := by
    unfold norm2 dot cross
    ring
  have pos (w : Pt) (h : firstHalf n w) : 0 ≤ cross n w :=
    h.elim le_of_lt (fun e => e.1.ge)
  have neg (w : Pt) (h : ¬firstHalf n w) : cross n w ≤ 0 :=
    le_of_not_gt (fun a => h (Or.inl a))
  unfold height
  rcases hf with ⟨a,b,c⟩ | ⟨a,b⟩ | ⟨a,b,c⟩
  · have ht : 0 ≤ dot x n - dot y n := by
      apply nonneg_of_mul_nonneg_right _ c
      rw [eq]
      exact add_nonneg (mul_nonneg (pos _ b) hxy) (mul_nonneg (pos _ a) hyx)
    rw [if_pos a,if_pos b,abs_of_nonneg ht]
    linarith
  · rw [if_pos a,if_neg b,abs_le]
    constructor <;> linarith only [(abs_le.mp hx).1,(abs_le.mp hy).1]
  · have ht : dot x n - dot y n ≤ 0 := by
      apply nonpos_of_mul_nonpos_right _ c
      rw [eq]
      exact add_nonpos (mul_nonpos_of_nonpos_of_nonneg (neg _ b) hxy)
        (mul_nonpos_of_nonpos_of_nonneg (neg _ a) hyx)
    rw [if_neg a,if_neg b,abs_of_nonpos ht]
    linarith

private theorem seam {n x y : Pt}
    (hx : |dot x n| ≤ 102/100) (hy : |dot y n| ≤ 102/100) :
    |dot x n - dot y n| ≤ height n x - height n y + 4*(102/100:ℝ) := by
  unfold height
  split <;> split <;> rw [abs_le] <;> constructor <;>
    linarith only [(abs_le.mp hx).1,(abs_le.mp hx).2,(abs_le.mp hy).1,(abs_le.mp hy).2]

variable {ι : Type*} [Fintype ι]

/-- The cut index is the sole possible wrap in the angular order.
The argument does not require a bound on the number of fans. -/
theorem polar_variation (q : ι ≃ ι) (p : ι → Pt) (n : Pt) (hn : unit n)
    (hbond : ∀ i, bond origin (p i))
    (hsep : ∀ i, (855/1000:ℝ)^2 ≤ d2 (p i) (p (q i)))
    (order : ∃ k, ∀ i, i ≠ k → forward n (p i) (p (q i))) :
    ∑ i, |dot (p i) n - dot (p (q i)) n| ≤ 4*(102/100:ℝ) := by
  obtain ⟨k,hk⟩ := order
  have hlen (i) : (98/100:ℝ)^2 ≤ norm2 (p i) ∧ norm2 (p i) ≤ (102/100:ℝ)^2 := by
    have h := hbond i
    simp only [bond,d2,origin,csub,zero_sub,norm2,dot,neg_mul_neg] at h ⊢
    constructor <;> linarith only [h.1,h.2]
  have hB (i) := abs_bound hn (hlen i).2
  let H (i) := height n (p i)
  have step (i) : |dot (p i) n - dot (p (q i)) n| ≤
      H i - H (q i) + (if i = k then 4*(102/100:ℝ) else 0) := by
    split
    · exact seam (hB i) (hB (q i))
    rename_i hi
    rw [add_zero]
    apply forward_bound (hk i hi) (hB i) (hB (q i))
    · exact exposed (hlen i).1 (hlen (q i)).2 (hsep i)
    · apply exposed (hlen (q i)).1 (hlen i).2
      have he : d2 (p (q i)) (p i) = d2 (p i) (p (q i)) := by
        simp only [d2,csub,norm2,dot]
        ring
      exact he.ge.trans' (hsep i)
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => step i)
  simpa only [Finset.sum_add_distrib,Finset.sum_sub_distrib,Equiv.sum_comp q H,
    sub_self,zero_add,Finset.sum_ite_eq',Finset.mem_univ,if_true] using h

theorem star_projection (q : ι ≃ ι) (p : ι → Pt) (s : ι → ℝ) (n : Pt) (hn : unit n)
    (hbond : ∀ i, bond origin (p i))
    (hsep : ∀ i, (855/1000:ℝ)^2 ≤ d2 (p i) (p (q i)))
    (order : ∃ k, ∀ i, i ≠ k → forward n (p i) (p (q i)))
    (ha : ∀ i, s (q i) = -s i) (hs : ∀ i, |s i| = 1) :
    |(∑ i, s i * dot (p i) n)/2| ≤ 102/100 :=
  alternating_projection q _ s ha hs (polar_variation q p n hn hbond hsep order)

end PlanarLJ.Cap
