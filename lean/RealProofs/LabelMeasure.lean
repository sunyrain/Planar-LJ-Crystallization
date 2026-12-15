import BodyMeasure
open MeasureTheory Filter Topology Set PlanarLJ.Model PlanarLJ.Analysis
noncomputable section
namespace PlanarLJ.RealCheck

private theorem left_convex (a b : Pt) : Convex ℝ {x | leftOf a b x} := by
  intro x hx y hy s t hs ht he
  change 0 < turn a b x at hx
  change 0 < turn a b y at hy
  change 0 < turn a b (s • x + t • y)
  have eq : turn a b (s • x + t • y) = s * turn a b x + t * turn a b y := by
    rw [show s = 1-t by linarith]
    simp [turn, cross, csub]
    ring
  rw [eq]
  rcases hs.eq_or_lt with rfl|hs'
  · simpa [show t = 1 by linarith] using hy
  · exact add_pos_of_pos_of_nonneg (mul_pos hs' hx) (mul_nonneg ht hy.le)

/-- For a fixed finite sample, all the triangle tests are constant in a neighborhood
of almost every point, including for the chosen witness in the archive. -/
theorem label_stable (n : ℕ) (p : Pt) (X : Config ℝ) :
    ∀ᵐ x ∂volume, ∀ᶠ y in 𝓝 x,
      label Real.sqrt n p X y = label Real.sqrt n p X x := by
  let T := relocate Real.sqrt n p
  have hh : ∀ᵐ x ∂volume, ∀ a ∈ X, ∀ b ∈ X,
      ∀ᶠ y in 𝓝 x, leftOf (T a) (T b) y ↔ leftOf (T a) (T b) x := by
    apply (eventually_all_finite X.finite_toSet).mpr
    intro a _
    apply (eventually_all_finite X.finite_toSet).mpr
    exact fun b _ => stable_ae (left_convex (T a) (T b))
  filter_upwards [hh] with x hx
  have hp : ∀ᶠ y in 𝓝 x, ∀ a ∈ X, ∀ b ∈ X,
      leftOf (T a) (T b) y ↔ leftOf (T a) (T b) x := by
    apply (eventually_all_finite X.finite_toSet).mpr
    exact fun a ha => (eventually_all_finite X.finite_toSet).mpr (hx a ha)
  filter_upwards [hp] with y hy
  have he : labelWitness Real.sqrt n p X y = labelWitness Real.sqrt n p X x := by
    ext z
    unfold labelWitness
    dsimp only
    constructor
    · rintro ⟨a,ha,b,hb,c,hc,u,v,w,q,r,s,i,j,k,l⟩
      exact ⟨a,ha,b,hb,c,hc,u,v,w,q,r,s,(hy a ha b hb).mp i,
        (hy b hb c hc).mp j,(hy c hc a ha).mp k,l⟩
    · rintro ⟨a,ha,b,hb,c,hc,u,v,w,q,r,s,i,j,k,l⟩
      exact ⟨a,ha,b,hb,c,hc,u,v,w,q,r,s,(hy a ha b hb).mpr i,
        (hy b hb c hc).mpr j,(hy c hc a ha).mpr k,l⟩
  classical
  let chooseLabel (U : Pt → Prop) := if h : ∃ z, U z then Classical.choose h else origin
  exact congrArg chooseLabel he

theorem label_values (n : ℕ) (p : Pt) (X : Config ℝ) :
    (Set.range (label Real.sqrt n p X)).Finite := by
  let D := {x | x ∈ X}
  have hd : D.Finite := X.finite_toSet
  apply ((hd.prod hd).image (fun w => sixth (csub w.2 w.1))).insert origin |>.subset
  rintro _ ⟨x,rfl⟩
  unfold label
  split
  · rename_i h
    obtain ⟨a,ha,b,hb,_,_,_,_,_,_,_,_,_,_,_,e⟩ := Classical.choose_spec h
    exact Or.inr ⟨(a,b),⟨ha,hb⟩,e.symm⟩
  · exact Or.inl rfl

private theorem tri_bound {a b c x : Pt} {R : ℝ} (h : OpenTri a b c x)
    (ha : dist a 0 < R) (hb : dist b 0 < R) (hc : dist c 0 < R) : dist x 0 < R := by
  have hd : leftOf a b c := by
    have ht := planeAverage (f := fun _ : Pt => (1:ℝ))
      ⟨0,0,1, by simp⟩ a b c x
    change 0 < turn a b c
    have h1 : 0 < turn a b x := h.1
    have h2 : 0 < turn b c x := h.2.1
    have h3 : 0 < turn c a x := h.2.2
    linarith
  simp only [Prod.dist_eq, Prod.fst_zero, Prod.snd_zero, Real.dist_eq, sub_zero, max_lt_iff,
    abs_lt] at ha hb hc ⊢
  have h1 := insidePositive hd h (f := fun z => z.1 + R) ⟨1,0,R,by simp⟩
    (by linarith) (by linarith) (by linarith)
  have h2 := insidePositive hd h (f := fun z => -z.1 + R) ⟨-1,0,R,by simp⟩
    (by linarith) (by linarith) (by linarith)
  have h3 := insidePositive hd h (f := fun z => z.2 + R) ⟨0,1,R,by simp⟩
    (by linarith) (by linarith) (by linarith)
  have h4 := insidePositive hd h (f := fun z => -z.2 + R) ⟨0,-1,R,by simp⟩
    (by linarith) (by linarith) (by linarith)
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

theorem label_support (n : ℕ) (p : Pt) (X : Config ℝ) :
    ∃ R : ℝ, ∀ x, label Real.sqrt n p X x ≠ origin → dist x 0 ≤ R := by
  let T := relocate Real.sqrt n p
  obtain ⟨R,hR⟩ := (X.finite_toSet.image (fun a => dist (T a) 0)).bddAbove
  have h : ∀ a ∈ X, dist (T a) 0 < R+1 := fun a ha =>
    lt_of_le_of_lt (hR (mem_image_of_mem _ ha)) (by linarith)
  refine ⟨R+1, fun x hx => ?_⟩
  unfold label at hx
  split at hx
  · rename_i he
    obtain ⟨a,ha,b,hb,c,hc,_,_,_,_,_,_,i,j,k,_⟩ := Classical.choose_spec he
    exact (tri_bound ⟨i,j,k⟩ (h a ha) (h b hb) (h c hc)).le
  · exact (hx rfl).elim

end PlanarLJ.RealCheck
