import Std

/-!
Two triangular blocks. Integer coordinates (u,v) represent (u/2, √3 v/2).
Thus four times the squared physical distance is Δu² + 3 Δv².
The facing rows have m points each. Their distance is √3 m.
This is a geometric obstruction to the all-edge neighbourhood argument.
No assumption about the ground states enters this file.
-/
namespace PlanarLJ.Window

abbrev Point := Int × Int
def p (upper : Bool) (m i j : Nat) : Point :=
  (2*(i : Int) + j, if upper then 2*(m : Int) + j else -(j : Int))

def site (m : Nat) (x : Point) : Prop :=
  ∃ side : Bool, ∃ i j : Nat, i < m ∧ j < m ∧ x = p side m i j

def norm4 (x : Point) : Int := x.1 * x.1 + 3 * (x.2 * x.2)
def d4 (x y : Point) : Int := norm4 (x.1 - y.1, x.2 - y.2)

def midpoint (m k : Nat) : Point := (2 * (k : Int), (m : Int))

theorem psq (x : Int) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -x := by omega
    have h' := Int.mul_nonneg hn hn
    simpa only [Int.neg_mul, Int.mul_neg, Int.neg_neg] using h'

theorem psq_pos (x : Int) (hx : x ≠ 0) : 0 < x*x := by
  by_cases h : 0 < x
  · exact Int.mul_pos h h
  · have hn : 0 < -x := by omega
    have h' := Int.mul_pos hn hn
    simpa only [Int.neg_mul, Int.mul_neg, Int.neg_neg] using h'

theorem injectiveSites (m i j k l : Nat) (hm : 0 < m) (a b : Bool)
    (h : p a m i j = p b m k l) : a = b ∧ i = k ∧ j = l := by
  cases a <;> cases b <;> simp [p] at h ⊢ <;> omega

theorem squareDistance (a : Bool) (m i j k : Nat) :
    d4 (p a m i j) (midpoint m k) =
      (2*(i:Int) + j - 2*(k:Int)) * (2*(i:Int) + j - 2*(k:Int)) +
      3 * ((m:Int) * m) + 6 * ((m:Int)*j) + 3 * ((j:Int)*j) := by
  cases a <;> simp [d4, norm4, p, midpoint] <;> grind

/-- A site belongs to the closed diameter disk only at an endpoint. -/
theorem onlyEndpoints (a : Bool) (m i j k : Nat)
    (h : d4 (p a m i j) (midpoint m k) ≤ 3 * ((m:Int)*m)) :
    i = k ∧ j = 0 := by
  rw [squareDistance] at h
  have h1 := psq (2*(i:Int) + j - 2*(k:Int))
  have h2 := Int.mul_nonneg (Int.natCast_nonneg m) (Int.natCast_nonneg j)
  have hj : j = 0 := by
    apply Classical.byContradiction
    intro hj
    have hp := psq_pos (j:Int) (by omega)
    omega
  subst j
  simp at h
  by_cases he : i = k
  · exact ⟨he,rfl⟩
  · have hp := psq_pos (2*(i:Int) - 2*(k:Int)) (by omega)
    omega

def emptyDiameter (m k : Nat) : Prop :=
  let a := p false m k 0
  let b := p true m k 0
  site m a ∧ site m b ∧ a ≠ b ∧
  d4 a (midpoint m k) = 3 * ((m:Int)*m) ∧
  d4 b (midpoint m k) = 3 * ((m:Int)*m) ∧
  (∀ x : Point, site m x → d4 x (midpoint m k) ≤ 3 * ((m:Int)*m) →
    x = a ∨ x = b)

theorem allEmpty (m k : Nat) (hk : k < m) : emptyDiameter m k := by
  have hm : 0 < m := by omega
  refine ⟨⟨false,k,0,hk,hm,rfl⟩, ⟨true,k,0,hk,hm,rfl⟩, ?_, ?_, ?_, ?_⟩
  · intro he
    have hbad := (injectiveSites m k 0 k 0 hm false true he).1
    cases hbad
  · rw [squareDistance]
    simp
  · rw [squareDistance]
    simp
  · intro x hx hd
    obtain ⟨a,i,j,_,_,rfl⟩ := hx
    obtain ⟨rfl,rfl⟩ := onlyEndpoints a m i j k hd
    cases a
    · exact Or.inl rfl
    · exact Or.inr rfl

theorem exceedsLongThreshold (m k : Nat) (hm : 0 < m) :
    10000 * d4 (p false m k 0) (p true m k 0) > 4 * 131^2 := by
  have h1 := psq_pos (m:Int) (by omega)
  have h2 : d4 (p false m k 0) (p true m k 0) = 12 * ((m:Int)*m) := by
    simp [d4, norm4, p]
    <;> grind
  omega

/-- Each rectangle has width 1/2, height √3 m. After factoring out
    √3, twice the total rectangular area is m². This is not o(N).
    The continuum area connection is treated separately. -/
def littleRatio (a n : Nat → Nat) : Prop :=
  ∀ d : Nat, 0 < d → ∃ M : Nat, ∀ m : Nat, M ≤ m → d * a m < n m

theorem stripsNotNegligible :
    ¬littleRatio (fun m => m*m) (fun m => 2*(m*m)) := by
  intro h
  obtain ⟨M,hm⟩ := h 2 (by decide)
  exact (Nat.lt_irrefl (2*(M*M))) (hm M (Nat.le_refl M))

/-- In contrast, if at most C m sites are marked and each covers at most
    B area units then the associated upper bound is o(2 m²). -/
theorem vertexUpperVanishes (B C : Nat) :
    littleRatio (fun m => B * (C * m)) (fun m => 2*(m*m)) := by
  intro d _
  refine ⟨d * (B*C) + 1, ?_⟩
  intro m hm
  have hl : d*(B*C) < m := by omega
  have h := Nat.mul_lt_mul_of_pos_right hl (by omega : 0 < m)
  change d * (B * (C * m)) < 2*(m*m)
  rw [← Nat.mul_assoc B C m, ← Nat.mul_assoc d (B*C) m]
  omega

end PlanarLJ.Window
