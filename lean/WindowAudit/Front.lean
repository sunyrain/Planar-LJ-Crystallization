import WindowAudit.Basic

/-! §§6.2–7: A comparison with two alternative ways to control the bottom
    extrema, selection of a support value, and summation at regular crossings.
    The existence and geometry of an arrival-time front are separate inputs. -/

noncomputable section
open Finset
namespace WindowAudit

/-- Same-parameter and split-at-the-bottom alternatives in Lemma 8.
    In the upper-extremum case the roles of λ and the Lipschitz bound switch. -/
theorem bottom_comparison {H a b s k₁ k₂ l G : ℝ}
    (h₁ : k₁ ≤ l) (h₂ : k₂ ≤ l) (hd : l*(b-a) ≤ G)
    (choice : H ≤ G ∨ a ≤ s ∧ s ≤ b ∧ H ≤ k₁*(s-a)+k₂*(b-s)) :
    H ≤ G := by
  rcases choice with h | ⟨ha,hb,h⟩
  · exact h
  linarith [mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr ha),
    mul_le_mul_of_nonneg_right h₂ (sub_nonneg.mpr hb)]

/-- Inputs are the two permitted outcomes for the side of arrival.
    When the path lies on an edge, the cheaper side has equal extrema. -/
theorem support_choice {ki kj li lj ui uj G : ℝ}
    (i : li ≤ ki ∧ ki ≤ ui) (j : lj ≤ kj ∧ kj ≤ uj)
    (lo : li-lj ≤ G) (up : ui-uj ≤ G)
    (arrival : ki = li ∨ kj = uj ∨ li = ui ∨ lj = uj) :
    ki-kj ≤ max (li-lj) (ui-uj) ∧ max (li-lj) (ui-uj) ≤ G := by
  constructor
  · have h := le_max_left (li-lj) (ui-uj)
    have h' := le_max_right (li-lj) (ui-uj)
    rcases arrival with l | r | l | r <;> linarith [i.1,i.2,j.1,j.2]
  · exact max_le lo up

theorem front_crossing {wi wj si sj G l : ℝ} (hl : 0 < l)
    (hs : (wi-l*si)-(wj-l*sj) ≤ G) :
    (wi-wj-G)/l ≤ si-sj := by
  rw [div_le_iff₀ hl]
  linarith

theorem simultaneous_lift (wi wj si sj l A : ℝ) (m : ℤ) :
    (wi-l*(si+m*(2*A)))-(wj-l*(sj+m*(2*A))) =
    (wi-l*si)-(wj-l*sj) := by ring

theorem loop_shift {s : ℕ → ℝ} {N : ℕ} {A : ℝ} (hw : s N = s 0 + 2*A) :
    (∑ k ∈ range N, (s k-s (k+1))) = -2*A := by
  rw [sum_range_sub', hw]
  ring

theorem front_loop {s w v l G : ℕ → ℝ} {N : ℕ} {A : ℝ}
    (hw : s N = s 0+2*A) (hl : ∀ k ∈ range N, 0 < l k)
    (hs : ∀ k ∈ range N, (w k-l k*s k)-(v k-l k*s (k+1)) ≤ G k) :
    (∑ k ∈ range N, (w k-v k-G k)/l k) ≤ -2*A := by
  exact (sum_le_sum (s:=range N) (f:=fun k => (w k-v k-G k)/l k)
    (g:=fun k => s k-s (k+1))
    (fun k hk => front_crossing (hl k hk) (hs k hk))).trans_eq (loop_shift hw)

theorem front_many {N : ℕ} (P : ℕ → ℝ) {A : ℝ} (h : 1 ≤ N) (ha : 0 ≤ A)
    (hd : ∀ j ∈ range N, P j ≤ -2*A) : (∑ j ∈ range N, P j) ≤ -2*A := by
  have hh : (1:ℝ) ≤ N := by exact_mod_cast h
  have he := sum_le_sum (s:=range N) hd
  rw [sum_const,nsmul_eq_mul,card_range] at he
  nlinarith

theorem front_jump {a b G : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : |a-b| ≤ G) :
    0 ≤ a+b+G ∧ b ≤ a+G ∧ a ≤ b+G := by
  obtain ⟨h1,h2⟩ := abs_le.mp hc
  constructor
  · exact add_nonneg (add_nonneg ha hb) ((abs_nonneg _).trans hc)
  exact ⟨by linarith,by linarith⟩

theorem front_derivative {P E dP dV A : ℝ} (hp : 0 ≤ P)
    (hv : dV = -E) (hd : dP ≤ -2*A) :
    2*P*dP-4*A*dV ≤ -4*A*(P-E) := by
  linarith only [mul_le_mul_of_nonneg_left hd hp,congrArg (fun t => A*t) hv]

/-- Bound after integrating the linear perimeter envelope and retaining
    the interface term, prior to removing the regularization error. -/
theorem front_integrated {P V A t I d v : ℝ} (ha : 0 < A)
    (lost : V-v+I ≤ (P+d)*t-A*t^2) :
    4*A*(V-v+I) ≤ (P+d)^2 := by
  nlinarith only [mul_le_mul_of_nonneg_left lost ha.le,sq_nonneg (P+d-2*A*t)]

theorem depth_gap {P T V A D c M F : ℝ} (hT : 0 ≤ T)
    (hi : P+T/6 ≤ F) (hc : c*M ≤ 1/8)
    (front : 2*Real.sqrt (A*(V+c*D)) ≤ P+c*M*T) :
    2*Real.sqrt (A*(V+c*D))+T/24 ≤ F := by
  linarith [mul_le_mul_of_nonneg_right hc hT]

end WindowAudit
