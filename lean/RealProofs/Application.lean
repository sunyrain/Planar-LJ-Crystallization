import PackingTable
open PlanarLJ.Model PlanarLJ.Analysis
noncomputable section
namespace PlanarLJ.RealCheck

/-- The energy margin with the vacuum term retained.
The first inequality in (34) and the geometry of (32) still have to supply
the two hypotheses for the limiting field. -/
theorem marginWithVacuum {σ P T v e M c : ℝ} (ht : 0 ≤ T) (hm : 0 ≤ M) (hM : M ≤ 22/15)
    (hc : c ≤ 17/200) (atomic : P + T/6 + v ≤ e)
    (geometric : σ ≤ P + c*M*T) : σ + T/24 + v ≤ e := by
  have hk : c*M ≤ 1/8 := by linarith [mul_le_mul_of_nonneg_right hc hm]
  linarith [mul_le_mul_of_nonneg_right hk ht]

theorem equalityWithVacuum {σ P T v e M c : ℝ} (ht : 0 ≤ T) (hv : 0 ≤ v)
    (hm : 0 ≤ M) (hM : M ≤ 22/15) (hc : c ≤ 17/200)
    (atomic : P + T/6 + v ≤ e) (geometric : σ ≤ P + c*M*T) (upper : e ≤ σ) :
    T = 0 ∧ v = 0 ∧ e = σ ∧ P = σ := by
  have h := marginWithVacuum ht hm hM hc atomic geometric
  have h0 : T = 0 := by linarith
  rw [h0] at geometric
  exact ⟨h0, by linarith, by linarith, by linarith⟩

/-- Accumulation of the position error for any path in the explicit
fixed-window estimate (8a). Step j is numbered from 1. -/
theorem path_drift (p q : ℕ → ℂ) (δ : ℝ) (h : p 0 = q 0) (n : ℕ)
    (stepError : ∀ j < n,
      ‖(p (j+1)-p j) - (q (j+1)-q j)‖ ≤ (1 + 18*((j:ℝ)+1))*δ) :
    ‖p n-q n‖ ≤ (9*(n:ℝ)^2 + 10*n)*δ := by
  induction n with
  | zero => simp [h]
  | succ n ih =>
    have he : p (n+1)-q (n+1) =
        (p n-q n) + ((p (n+1)-p n)-(q (n+1)-q n)) := by ring
    rw [he]
    apply (norm_add_le _ _).trans
    have prev := ih (fun j hj => stepError j (by omega))
    have cur := stepError n (Nat.lt_succ_self n)
    push_cast
    linarith

theorem window_error (p q : ℕ → ℂ) {δ η : ℝ} {n : ℕ} (hn : 0 < n)
    (hδ : 0 ≤ δ) (hη : 0 < η) (hsize : δ ≤ η/(40*(n:ℝ)^2)) (h : p 0 = q 0)
    (stepError : ∀ j < n,
      ‖(p (j+1)-p j) - (q (j+1)-q j)‖ ≤ (1 + 18*((j:ℝ)+1))*δ) :
    ∀ k ≤ n, ‖p k-q k‖ < η/2 := by
  intro k hk
  have h1 : (k:ℝ) ≤ n := by exact_mod_cast hk
  have h2 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h3 : 9*(k:ℝ)^2 + 10*k ≤ 19*(n:ℝ)^2 := by nlinarith
  have h4 := (le_div_iff₀ (by positivity)).mp hsize
  have h5 := path_drift p q δ h k (fun j hj => stepError j (by omega))
  linarith [mul_le_mul_of_nonneg_right h3 hδ]

/-- The covering radius and the error in the forward direction force
the reverse match to use the same atom. -/
theorem reverse_match {X : Set ℂ} {x y z : ℂ} {η : ℝ} (hη : η ≤ 1/5)
    (sep : ∀ a ∈ X, ∀ b ∈ X, a ≠ b → (855:ℝ)/1000 ≤ dist a b)
    (hx : x ∈ X) (hy : y ∈ X)
    (cover : dist x z ≤ 1 / Real.sqrt 3) (matchY : dist y z < η/2) : x = y := by
  have h3 : (5:ℝ)/3 < Real.sqrt 3 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3), Real.sqrt_nonneg 3]
  have h4 : (1:ℝ) / Real.sqrt 3 < 3/5 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
  by_contra hne
  have he := dist_triangle x z y
  rw [dist_comm z y] at he
  linarith [sep x hx y hy hne]

/-- All analytic inputs are arguments. This result does not prove their existence. -/
theorem from_estimates
    (T : Table) (table : ValidTable T) (bins : BinGeometry T)
    (spectrum : ∀ B : Bulk ℝ, B.correct → Nonempty (SpectralBounds B))
    (lower : ∀ B : Bulk ℝ, B.correct → sharpBulk B → RectangleLower15 B)
    (rect : ∀ B : Bulk ℝ, B.correct → sharpBulk B → ∀ c, CellLaw B Real.sqrt c →
      RectangleRecovery18 B c)
    (outer : ∀ B : Bulk ℝ, B.correct → sharpBulk B → ∀ S : Surface ℝ,
      S.correct B Real.sqrt → OuterRecovery18 B S.c)
    (profiles : ∀ B : Bulk ℝ, B.correct → sharpBulk B → ∀ F : ℕ → ℝ,
      (∀ n, minimum B n (F n)) → ∀ S : Surface ℝ, S.correct B Real.sqrt →
      ProfilesAvailable B Real.sqrt S F) : RealTarget := by
  apply real_selection (packing_of_table table bins) _ _ _ profiles
  · intro B hb
    obtain ⟨s⟩ := spectrum B hb
    exact comparison_of_spectrum s
  · intro B hb sharp c hc
    exact rectangle_of_15_18 (lower B hb sharp) (rect B hb sharp c hc)
  · intro B hb sharp S hs
    exact polygon_of_18 hb (outer B hb sharp S hs)

end PlanarLJ.RealCheck
