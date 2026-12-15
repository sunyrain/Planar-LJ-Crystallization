import Std

/-!
An epsilon-free form of the subsequence principle used in §8.
For example, use P n := |(F n - n e*)/√n - 2√(A b)| < δ for fixed δ,
or the two-sided Hausdorff test at fixed tolerance δ.
-/
namespace PlanarLJ.Extraction

def Increasing (f : Nat → Nat) : Prop := ∀ n, f n < f (n+1)
def Eventually (P : Nat → Prop) : Prop := ∃ N, ∀ n, N ≤ n → P n

theorem subseqCriterion (P : Nat → Prop)
    (h : ∀ f : Nat → Nat, Increasing f →
      ∃ g : Nat → Nat, Increasing g ∧ Eventually (fun n => P (f (g n)))) :
    Eventually P := by
  apply Classical.byContradiction
  intro hneg
  have hbad : ∀ n : Nat, ∃ m : Nat, n ≤ m ∧ ¬ P m := by
    intro n
    apply Classical.byContradiction
    intro hnone
    apply hneg
    refine ⟨n, ?_⟩
    intro m hm
    apply Classical.byContradiction
    intro hp
    exact hnone ⟨m,hm,hp⟩
  let bad := fun n => Classical.choose (hbad n)
  have specs : ∀ n, n ≤ bad n ∧ ¬ P (bad n) :=
    fun n => Classical.choose_spec (hbad n)
  let f : Nat → Nat := Nat.rec (motive := fun _ => Nat) (bad 0)
    (fun _ a => bad (a+1))
  have hstep : ∀ n, f (n+1) = bad (f n + 1) := by
    intro n
    rfl
  have hinc : Increasing f := by
    intro n
    rw [hstep]
    exact (specs (f n+1)).1
  have hall : ∀ n, ¬P (f n) := by
    intro n
    cases n with
    | zero => exact (specs 0).2
    | succ n => exact (specs (f n+1)).2
  obtain ⟨g,_,N,hN⟩ := h f hinc
  exact hall (g N) (hN N (Nat.le_refl N))

/-- A diagonal choice with n > j·r⁻² for radius 1/r.
    The threshold may include finitely many test-function and L¹ conditions.
    Only the choice lemma is asserted, not the analytical estimates. -/
theorem diagonal (good : Nat → Nat → Prop) (r : Nat → Nat)
    (hp : ∀ j, Eventually (good j)) :
    ∃ f : Nat → Nat, Increasing f ∧
      ∀ j, good j (f j) ∧ j * (r j)^2 < f j := by
  let threshold := fun j => Classical.choose (hp j)
  let start := fun j => max (threshold j) (j * (r j)^2 + 1)
  let f : Nat → Nat := Nat.rec (motive := fun _ => Nat) (start 0)
    (fun j a => max (start (j+1)) (a+1))
  have hstep : ∀ j, f (j+1) = max (start (j+1)) (f j+1) := by
    intro j
    rfl
  refine ⟨f, ?_, ?_⟩
  · intro j
    rw [hstep]
    exact Nat.le_max_right _ _
  · intro j
    have hk : start j ≤ f j := by
      cases j with
      | zero => exact Nat.le_refl _
      | succ j => exact Nat.le_max_left _ _
    have h1 : threshold j ≤ f j := Nat.le_trans (Nat.le_max_left _ _) hk
    have h2 : j * (r j)^2 + 1 ≤ f j := Nat.le_trans (Nat.le_max_right _ _) hk
    exact ⟨Classical.choose_spec (hp j) (f j) h1, h2⟩

end PlanarLJ.Extraction
