import ArcKernel
import GridBridge

noncomputable section
namespace PlanarLJ.RealCheck

def Cubic.val (p : Cubic) (x : ℝ) : ℝ :=
  p.a + p.b*x + p.c*(2*x^2-1) + p.d*(4*x^3-3*x)

def polar3 (p : Cubic) (x y z : ℝ) : ℝ :=
  p.a + p.b*((x+y+z)/3) + p.c*(2*(x*y+y*z+z*x)/3-1) +
    p.d*(4*x*y*z-(x+y+z))

theorem cubic_add (p q : Cubic) (x : ℝ) : (p.add q).val x = p.val x + q.val x := by
  simp only [Cubic.add,Cubic.val,Int.cast_add]
  ring

theorem cubic_zero (x : ℝ) : Cubic.zeros.val x = 0 := by simp [Cubic.val,Cubic.zeros]

private theorem polar_diag (p : Cubic) (x : ℝ) : polar3 p x x x = p.val x := by
  unfold polar3 Cubic.val
  ring

private theorem polar_rot (p : Cubic) (x y z : ℝ) :
    polar3 p x y z = polar3 p y z x := by unfold polar3; ring

private theorem polar_int (p : Cubic) (D l h t : ℤ) (hd : 0 < D)
    (hp : 0 ≤ polInt p D l h t) :
    0 ≤ polar3 p (l/D) (h/D) (t/D) := by
  have hD : (0:ℝ) < D := by exact_mod_cast hd
  have he : ((polInt p D l h t : ℤ):ℝ) =
      3*(D:ℝ)^3 * polar3 p (l/D) (h/D) (t/D) := by
    unfold polInt polar3
    push_cast
    field_simp
    ring
  have h : (0:ℝ) ≤ polInt p D l h t := by exact_mod_cast hp
  rw [he] at h
  exact nonneg_of_mul_nonneg_right h (by positivity)

private theorem polar_mix {p : Cubic} {l h x y z : ℝ} (hl : l ≤ x) (hh : x ≤ h)
    (ha : 0 ≤ polar3 p l y z) (hb : 0 ≤ polar3 p h y z) : 0 ≤ polar3 p x y z := by
  rcases (hl.trans hh).eq_or_lt with rfl|ht
  · rwa [le_antisymm hl hh] at ha
  have he : (h-l)*polar3 p x y z =
      (h-x)*polar3 p l y z + (x-l)*polar3 p h y z := by unfold polar3; ring
  exact nonneg_of_mul_nonneg_right (he.ge.trans' (add_nonneg
    (mul_nonneg (sub_nonneg.mpr hh) ha) (mul_nonneg (sub_nonneg.mpr hl) hb))) (sub_pos.mpr ht)

private theorem polar_interval {p : Cubic} {l h x : ℝ} (hl : l ≤ x) (hh : x ≤ h)
    (h₀ : 0 ≤ polar3 p l l l) (h₁ : 0 ≤ polar3 p l l h)
    (h₂ : 0 ≤ polar3 p l h h) (h₃ : 0 ≤ polar3 p h h h) :
    0 ≤ p.val x := by
  have m₀ : 0 ≤ polar3 p x l l :=
    polar_mix hl hh h₀ (by rw [polar_rot]; exact h₁)
  have m₁ : 0 ≤ polar3 p x l h :=
    polar_mix hl hh h₁ (by rw [polar_rot]; exact h₂)
  have m₂ : 0 ≤ polar3 p x h h := polar_mix hl hh h₂ h₃
  have n₀ : 0 ≤ polar3 p x x l := polar_mix hl hh
    (by rw [polar_rot]; exact m₀) (by rw [polar_rot]; exact m₁)
  have n₁ : 0 ≤ polar3 p x x h := polar_mix hl hh
    (by rw [show polar3 p l x h = polar3 p x l h by unfold polar3; ring]; exact m₁)
    (by rw [polar_rot]; exact m₂)
  rw [← polar_diag]
  exact polar_mix hl hh (by rw [polar_rot]; exact n₀) (by rw [polar_rot]; exact n₁)

/-- A subdivision certificate proves nonnegativity on the full real interval. -/
theorem cub_sound {p : Cubic} {D l h : ℤ} {k : ℕ} (hd : 0 < D)
    (hc : cubOK p D l h k = true) {x : ℝ} (hl : (l:ℝ)/D ≤ x) (hh : x ≤ (h:ℝ)/D) :
    0 ≤ p.val x := by
  induction k generalizing D l h with
  | zero =>
    simp only [cubOK,Bool.and_eq_true,decide_eq_true_eq] at hc
    obtain ⟨⟨⟨h₀,h₁⟩,h₂⟩,h₃⟩ := hc
    exact polar_interval hl hh (polar_int _ _ _ _ _ hd h₀) (polar_int _ _ _ _ _ hd h₁)
      (polar_int _ _ _ _ _ hd h₂) (polar_int _ _ _ _ _ hd h₃)
  | succ k ih =>
    rw [cubOK,Bool.and_eq_true] at hc
    have hd' : 0 < 2*D := by omega
    have he (n : ℤ) : ((↑(2*n:ℤ):ℝ)/↑(2*D:ℤ)) = (n:ℝ)/D := by push_cast; ring
    rcases le_total x ((↑(l+h:ℤ):ℝ)/↑(2*D:ℤ)) with a|b
    · exact ih hd' hc.1 (by rwa [he]) a
    · exact ih hd' hc.2 b (by rwa [he])

theorem density_nonneg {C : RingData} (hc : circleOK C = true)
    {x : ℝ} (hl : -1 ≤ x) (hh : x ≤ 1) : 0 ≤ C.poly.val x := by
  simp only [circleOK,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact cub_sound (by decide) hc.2 (by simpa using hl) (by simpa using hh)

end PlanarLJ.RealCheck
