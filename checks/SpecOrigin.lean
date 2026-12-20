import CapKernel
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

variable {B : Bulk ℝ} {H V : ℝ → ℝ}

/-- V(s) is the physical Fourier density at squared frequency s / b²,
divided by b. The dual triangular lattice is a rotated copy scaled by 1/b. -/
def Poisson (B : Bulk ℝ) (H V : ℝ → ℝ) : Prop :=
  ∀ᶠ t in 𝓝 (1:ℝ), Tendsto (fun k => vsum (latticeBox B.b k)
    (fun p => H (norm2 p/t) - t * V (t*norm2 p))) atTop (𝓝 0)

private theorem box_bound {b : ℝ} (hb : 4*b*b = 3)
    (f : Pt → ℝ) (a c : ℝ) (h₁ : ∀ p, norm2 p = 1 → f p = a)
    (h₃ : ∀ p, norm2 p = 3 → f p = c)
    (h : ∀ p, Lattice b p → 2 ≤ norm2 p → f p ≤ 0) (k : ℕ) :
    vsum (latticeBox b (k+1)) f ≤ f origin + 6*a + 2*c := by
  induction k with
  | zero =>
    rw [latticeBox,appendSum,latticeBox]
    have ht (x y : ℝ) : norm2 (latticePoint b x y) = x^2 + x*y + y^2 := by
      unfold norm2 dot latticePoint
      dsimp
      linear_combination y^2/4 * hb
    norm_num [shell,axis,natR_real,vsum]
    rw [h₃ (latticePoint b 1 1) (by norm_num [ht]),
        h₁ (latticePoint b 1 (-1)) (by norm_num [ht]),
        h₁ (latticePoint b 1 0) (by norm_num [ht]),
        h₁ (latticePoint b (-1) 1) (by norm_num [ht]),
        h₃ (latticePoint b (-1) (-1)) (by norm_num [ht]),
        h₁ (latticePoint b (-1) 0) (by norm_num [ht]),
        h₁ (latticePoint b 0 1) (by norm_num [ht]),
        h₁ (latticePoint b 0 (-1)) (by norm_num [ht])]
    linarith
  | succ k ih =>
    rw [latticeBox,appendSum]
    have h' (p) (hp : p ∈ shell b (k+1)) : f p ≤ 0 := by
      apply h _ (shellLattice b (k+1) hp)
      have hl := shellLower hb (k+1) p hp
      rw [natR_real] at hl
      push_cast at hl
      nlinarith [(Nat.cast_nonneg (α := ℝ) k)]
    suffices vsum (shell b (k+1)) f ≤ 0 by linarith
    generalize shell b (k+1) = X at h' ⊢
    clear ih
    induction X with
    | nil => exact le_rfl
    | cons p X hi =>
      exact add_nonpos (h' p (by simp)) (hi fun q hq => h' q (List.mem_cons_of_mem _ hq))

/-- Undifferentiated Poisson suffices. At t=1 all nonzero residuals vanish,
and nearby their signs trap the two origin values by a scalar polynomial. -/
theorem tangent_origin {z w d D : ℝ}
    (h : ∀ᶠ t in 𝓝 (1:ℝ), 0 ≤ z + d*(t^6-2*t^3) + 6*D - t*w)
    (h₁ : z + d*(1^6-2*1^3) + 6*D - 1*w ≤ 0) :
    w = 0 ∧ z = d - 6*D := by
  have hm : IsLocalMin (fun t => z + d*(t^6-2*t^3) + 6*D - t*w) 1 :=
    h.mono fun _ ht => le_trans h₁ ht
  have ht := hasDerivAt_id' (1:ℝ)
  have hd := hm.hasDerivAt_eq_zero ((((((ht.pow 6).sub ((ht.pow 3).const_mul 2)).const_mul d).const_add z).add_const
    (6*D)).sub (ht.mul_const w))
  have hh := h.self_of_nhds
  norm_num at hd
  constructor <;> linarith

private theorem boundP (hb : B.correct) {t u : ℝ}
    (hp : Tendsto (fun k => vsum (latticeBox B.b k)
      (fun p => H (norm2 p/t) - t * V (t*norm2 p))) atTop (𝓝 0))
    (h1 : u * (H (1/t) - t*V (t*1) - lj (alpha B) (1/t)) ≤ u*Dcost)
    (hh : ∀ p, Lattice B.b p → 2 ≤ norm2 p →
      u * (H (norm2 p/t) - t*V (t*norm2 p) - lj (alpha B) (norm2 p/t)) ≤ 0) :
    0 ≤ u*(H 0 + (-2*eStar B)*(t^6-2*t^3) + 6*Dcost - t*V 0) := by
  let a := alpha B
  let A := -(a^2*t^6)
  let C := 2*a*t^3
  let r := fun n : ℝ => H (n/t)-t*V (t*n) - lj a (n/t)
  let f := fun p : Pt => u*((H (norm2 p/t)-t*V (t*norm2 p)) +
    (A*zterm 6 p + C*zterm 3 p))
  have eq (p : Pt) (hs : 0 < norm2 p) : f p = u*r (norm2 p) := by
    have hn : p ≠ origin := by rintro rfl; simp [norm2,dot,origin] at hs
    simp only [f,A,C,r,zterm,if_neg hn,lj,div_div_eq_mul_div,div_pow]
    ring
  have h3 : u*r 3 ≤ 0 := by
    have hn : norm2 (latticePoint B.b 1 1) = 3 := by rw [triMetric hb.2.1]; norm_num
    simpa only [hn,r,a] using hh (latticePoint B.b 1 1)
      ⟨1,1,by norm_num [intR,natR_real]⟩ (by rw [hn]; norm_num)
  have ho : f origin = u*(H 0-t*V 0) := by simp [f,norm2,dot,origin,zterm]
  have hlim : Tendsto (fun k => vsum (latticeBox B.b k) f) atTop
      (𝓝 (u*(0 + (A*B.z12+C*B.z6)))) := by
    simp only [f,sum_mul,sum_add]
    exact (hp.add (((limit_iff.mp hb.2.2.2.2.2).const_mul A).add
      ((limit_iff.mp hb.2.2.2.2.1).const_mul C))).const_mul u
  have hle : u*(0 + (A*B.z12+C*B.z6)) ≤ u*(H 0-t*V 0)+6*(u*Dcost) := by
    apply le_of_tendsto hlim
    filter_upwards [eventually_ge_atTop 1] with k hk
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [hk]
    have hbnd := box_bound hb.2.1 f (u*r 1) (u*r 3)
      (fun p h => by rw [eq p (by linarith),h]) (fun p h => by rw [eq p (by linarith),h])
      (fun p h h' => by rw [eq p (by linarith)]; exact hh p h h') k
    change u*r 1 ≤ u*Dcost at h1
    rw [ho] at hbnd
    linarith only [hbnd,h1,h3]
  have hz : A*B.z12+C*B.z6 = 2*eStar B*(t^6-2*t^3) := by
    have hpos := hb.2.2.2.1
    unfold A C a alpha eStar
    field_simp
    ring
  rw [hz] at hle
  linarith only [hle]

/-- The origin is determined before checking the small positive frequencies.
Only frequencies with scalar argument at least 1/2 are used here. -/
theorem origin_values (hb : B.correct) (hp : Poisson B H V)
    (hf : ∀ s, (131/100:ℝ)^2 ≤ s → H s ≤ lj (alpha B) s)
    (hc : ∀ s, (855/1000:ℝ)^2 ≤ s → s ≤ (131/100:ℝ)^2 →
      36*penal Real.sqrt s ≤ Dcost + lj (alpha B) s - H s)
    (hv : ∀ s, 1/2 ≤ s → 0 ≤ V s)
    (hu : H 1 = Dcost + lj (alpha B) 1 ∧ V 1 = 0)
    (hn : ∀ p, Lattice B.b p → 2 ≤ norm2 p →
      H (norm2 p) = lj (alpha B) (norm2 p) ∧ V (norm2 p) = 0) :
    V 0 = 0 ∧ H 0 = -2*eStar B - 6*Dcost := by
  apply tangent_origin
  · filter_upwards [hp, Ioo_mem_nhds (show (9/10:ℝ) < 1 by norm_num)
      (show (1:ℝ) < 11/10 by norm_num)] with t ht ht'
    have ht0 : 0 < t := by linarith [ht'.1]
    rw [← one_mul (H 0 + _ + _ - _)]
    apply boundP (u := 1) hb ht
    · have h₁ : (855/1000:ℝ)^2 ≤ 1/t := (le_div_iff₀ ht0).mpr (by linarith [ht'.2])
      have h₂ : 1/t ≤ (131/100:ℝ)^2 := (div_le_iff₀ ht0).mpr (by linarith [ht'.1])
      linarith only [hc _ h₁ h₂,penalNonneg Real.sqrt (by positivity : 0 < 1/t),
        mul_nonneg ht0.le (hv (t*1) (by linarith [ht'.1]))]
    · intro p _ h
      have h₁ : (131/100:ℝ)^2 ≤ norm2 p/t := (le_div_iff₀ ht0).mpr (by linarith [ht'.2])
      have h₂ : 1/2 ≤ t*norm2 p := by nlinarith [ht'.1]
      linarith only [hf _ h₁,mul_nonneg ht0.le (hv _ h₂)]
  · have h := boundP (u := -1) hb hp.self_of_nhds
      (by simp only [one_div,inv_one,mul_one,one_mul,hu.1,hu.2]; linarith)
      (fun p hl hg => by simp [ (hn p hl hg).1, (hn p hl hg).2 ])
    linarith only [h]

end PlanarLJ.Spectral
