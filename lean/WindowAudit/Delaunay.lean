import WindowAudit.Counterexample

/-! A Delaunay face containing the middle of a strict edge must use both endpoints.
    Only midpoint coverage and the empty circumdisc property are needed.
    The argument also handles cocircular sites, including diagonals chosen either way. -/

noncomputable section
open Finset MeasureTheory Filter Topology
open scoped ENNReal
namespace WindowAudit

/-- The positive barycentric support of a face containing the midpoint of a,b.
    Zero coefficients are omitted, so a midpoint on a side is allowed. -/
def midSupport (a b : P) (F : Finset P) (w : P → ℝ) : Prop :=
  (∀ x ∈ F, 0 < w x) ∧ ∑ x ∈ F, w x = 1 ∧
    (∑ x ∈ F, w x * x.1) = (a.1 + b.1)/2 ∧
    (∑ x ∈ F, w x * x.2) = (a.2 + b.2)/2

/-- A sufficient property of the undirected edges of a Delaunay triangulation.
    For each midpoint take a containing closed triangle and its empty circumdisc.
    On a line the adjacent segments and their diameter discs suffice. -/
def delaunayCover (S : Finset P) (E : Finset Edge) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∃ (F : Finset P) (w : P → ℝ) (o : P) (r : ℝ),
    F ⊆ S ∧ midSupport a b F w ∧ (∀ x ∈ F, d2 o x = r) ∧
    (∀ x ∈ S, r ≤ d2 o x) ∧
    ∀ x ∈ F, ∀ y ∈ F, x ≠ y → (x,y) ∈ E ∨ (y,x) ∈ E

/-- The difference of the powers of two circles is affine. -/
def powerDiff (c o : P) (s r : ℝ) (x : P) :=
  d2 c x - s - (d2 o x - r)

theorem power_mid {a b : P} {F : Finset P} {w : P → ℝ}
    (h : midSupport a b F w) (c o : P) (s r : ℝ) :
    ∑ x ∈ F, w x * powerDiff c o s r x =
      (powerDiff c o s r a + powerDiff c o s r b)/2 := by
  let k := c.1^2 + c.2^2 - o.1^2 - o.2^2 - s + r
  have lin (x : P) : w x * powerDiff c o s r x =
      k * w x + (2 * (o.1 - c.1)) * (w x * x.1) +
        (2 * (o.2 - c.2)) * (w x * x.2) := by
    unfold k powerDiff d2
    ring
  simp_rw [lin]
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,
    h.2.1,h.2.2.1,h.2.2.2]
  unfold k powerDiff d2
  ring

private theorem support_ne {a b : P} {F : Finset P} {w : P → ℝ}
    (h : midSupport a b F w) (hne : a ≠ b) {z : P} (hz : z = a ∨ z = b) :
    ¬ ∀ x ∈ F, x = z := by
  intro hall
  have he (f : P → ℝ) : ∑ x ∈ F, w x * f x = f z := by
    calc
      _ = ∑ x ∈ F, w x * f z := sum_congr rfl fun x hx => by rw [hall x hx]
      _ = f z := by rw [← sum_mul,h.2.1,one_mul]
  have ex : (a.1 + b.1)/2 = z.1 := h.2.2.1.symm.trans (he Prod.fst)
  have ey : (a.2 + b.2)/2 = z.2 := h.2.2.2.symm.trans (he Prod.snd)
  apply hne
  rcases hz with rfl|rfl <;> ext <;> linarith

theorem strict_forced {S : Finset P} {E : Finset Edge} (h : delaunayCover S E)
    {a b : P} (he : strictEdge S (a,b)) : (a,b) ∈ E ∨ (b,a) ∈ E := by
  change a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ ∃ c : P, d2 c a = d2 c b ∧
    ∀ p ∈ S, p ≠ a → p ≠ b → d2 c a < d2 c p at he
  obtain ⟨ha,hb,hne,c,heq,hstrict⟩ := he
  obtain ⟨F,w,o,r,hsub,hm,hon,hempty,hedges⟩ := h a ha b hb hne
  let f := powerDiff c o (d2 c a) r
  have hf (x : P) (hx : x ∈ F) : f x = d2 c x - d2 c a := by
    simp [f,powerDiff,hon x hx]
  have hn (x : P) (hx : x ∈ F) : 0 ≤ w x * f x := by
    apply mul_nonneg (hm.1 x hx).le
    rw [hf x hx]
    by_cases hxa : x = a
    · simp [hxa]
    by_cases hxb : x = b
    · simp [hxb,heq]
    exact sub_nonneg.mpr (hstrict x (hsub hx) hxa hxb).le
  have zero : ∑ x ∈ F, w x * f x = 0 := by
    apply le_antisymm _ (sum_nonneg hn)
    rw [show ∑ x ∈ F, w x * f x = (f a + f b) / 2 from power_mid hm _ _ _ _]
    unfold f powerDiff
    linarith [hempty a ha, hempty b hb]
  have onlyEnds (x : P) (hx : x ∈ F) : x = a ∨ x = b := by
    by_contra! hnot
    have hp := mul_pos (hm.1 x hx) (sub_pos.mpr (hstrict x (hsub hx) hnot.1 hnot.2))
    have hz := (sum_eq_zero_iff_of_nonneg hn).mp zero x hx
    rw [hf x hx] at hz
    exact hp.ne' hz
  have af : a ∈ F := by
    by_contra ha'
    exact support_ne hm hne (Or.inr rfl) fun x hx =>
      (onlyEnds x hx).resolve_left (fun t => ha' (t ▸ hx))
  have bf : b ∈ F := by
    by_contra hb'
    exact support_ne hm hne (Or.inl rfl) fun x hx =>
      (onlyEnds x hx).resolve_right (fun t => hb' (t ▸ hx))
  exact hedges a af b bf hne

def allTubes (E : Finset Edge) (δ H : ℝ) : Set P :=
  {p | ∃ e ∈ E, strained δ e ∧ ∃ t ∈ Set.Icc (0:ℝ) 1, d2 p (along e t) < H^2}

theorem strict_tubes_subset {S : Finset P} {E : Finset Edge} (h : delaunayCover S E)
    (δ H : ℝ) : edgeTubes S δ H ⊆ allTubes E δ H := by
  rintro p ⟨⟨a,b⟩,he,hs,t,ht,hp⟩
  rcases strict_forced h he with h₁|h₂
  · exact ⟨(a,b),h₁,hs,t,ht,hp⟩
  refine ⟨(b,a),h₂,?_,1-t,⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩,?_⟩
  · simpa only [strained,lengthE,d2_symm b a] using hs
  · rw [show along (b,a) (1-t) = along (a,b) t by ext <;> simp [along] <;> ring]
    exact hp

/-- Every admissible choice of diagonals gives the same uniform lower bound. -/
theorem delaunay_area_lower {m : ℕ} (hm : 1 ≤ m) {E : Finset Edge}
    (h : delaunayCover (X m) E) {δ H : ℝ} (hδ : δ ≤ 2/100) (hH : 1 ≤ H) :
    ENNReal.ofReal b ≤ volume (allTubes E δ H) / (X m).card :=
  (macroscopic_lower hm hδ hH).trans
    (ENNReal.div_le_div_right (measure_mono (strict_tubes_subset h δ H)) _)

/-- The actual all-edge statement with arbitrary choices of the diagonals. -/
theorem delaunay_nonvanishing (E : ℕ → Finset Edge)
    (h : ∀ m : ℕ, 1 ≤ m → delaunayCover (X m) (E m))
    {δ H : ℝ} (hδ : δ ≤ 2/100) (hH : 1 ≤ H) :
    ¬ Tendsto (fun m : ℕ => volume (allTubes (E m) δ H) / (X m).card) atTop (𝓝 0) :=
  no_vanishing_superset hδ hH _ fun m hm => strict_tubes_subset (h m hm) δ H

end WindowAudit
