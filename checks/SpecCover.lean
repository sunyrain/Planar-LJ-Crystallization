import CapKernel
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

/-- Exact common denominator of the 2,129 terminal intervals. -/
def tick (i : ℕ) : ℝ := i/819200000000

structure Row where
  a : ℕ
  b : ℕ
  score : ℕ

def Row.lo (r : Row) := tick r.a
def Row.hi (r : Row) := tick r.b
def Row.lower (r : Row) : ℝ := r.score / 10^16

structure Band where
  a : ℕ
  b : ℕ
  node : ℕ
  rows : List Row

def chain {α : Type} (l r : α → ℕ) (test : α → Bool) (u : ℕ) :
    ℕ → List α → Bool
  | a, [] => a == u
  | a, x::xs => (a == l x && decide (l x < r x) && test x) && chain l r test u (r x) xs

def valid (b : Band) : Bool :=
  (b.node == 0 || (decide (b.a ≤ 819200000000*b.node) &&
    decide (819200000000*b.node ≤ b.b))) &&
  chain Row.a Row.b (fun i => decide (0 < i.score)) b.b b.a b.rows

def bands (a b : ℕ) (xs : List Band) := chain Band.a Band.b valid b a xs

theorem hit {α : Type} {l r : α → ℕ} {test : α → Bool} {u a : ℕ}
    {xs : List α} (hc : chain l r test u a xs = true) (ha : tick a < tick u)
    {t : ℝ} (ht : t ∈ Set.Icc (tick a) (tick u)) :
    ∃ i ∈ xs, test i = true ∧ l i < r i ∧ t ∈ Set.Icc (tick (l i)) (tick (r i)) := by
  induction xs generalizing a with
  | nil =>
    simp only [chain,beq_iff_eq] at hc
    exact (ha.ne (congrArg tick hc)).elim
  | cons x xs ih =>
    simp only [chain,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hc
    rcases hc with ⟨⟨⟨rfl,hx⟩,h⟩,h'⟩
    rcases le_or_gt t (tick (r x)) with hh|hh
    · exact ⟨x,List.mem_cons_self, h, hx, ht.1, hh⟩
    obtain ⟨i,hi,e,he⟩ := ih h' (hh.trans_le ht.2) ⟨hh.le,ht.2⟩
    exact ⟨i,List.mem_cons_of_mem x hi,e,he⟩

theorem row_hit {b : Band} (hb : valid b = true)
    (hab : tick b.a < tick b.b) {s : ℝ} (hs : s ∈ Set.Icc (tick b.a) (tick b.b)) :
    ∃ r ∈ b.rows, 0 < r.lower ∧ s ∈ Set.Icc r.lo r.hi := by
  obtain ⟨i,hi,h,_,hs⟩ := hit (Bool.and_eq_true_iff.mp hb).2 hab hs
  change decide (0 < i.score) = true at h
  have h' := of_decide_eq_true h
  exact ⟨i,hi,by unfold Row.lower; positivity,hs⟩

theorem anchor_mem {b : Band} (hb : valid b = true) (hn : b.node ≠ 0) :
    (b.node:ℝ) ∈ Set.Icc (tick b.a) (tick b.b) := by
  have h := (Bool.and_eq_true_iff.mp hb).1
  simp only [beq_iff_eq,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨h₁,h₂⟩ := h.resolve_left hn
  unfold tick
  constructor
  · rw [div_le_iff₀ (by norm_num),mul_comm]
    exact_mod_cast h₁
  · rw [le_div_iff₀ (by norm_num),mul_comm]
    exact_mod_cast h₂

end PlanarLJ.Spectral
