import CapWindowBad
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap

namespace Window

open Push Classical
variable {X : Config ℝ} {M : Mesh} {B : Bulk ℝ} {J : KernelData B} {a b c : Pt}
  {δ L e : ℝ} {h : ℕ → ℕ} {Y : ℕ → Layer}

def failures (X : Config ℝ) (δ : ℝ) : Finset Pt :=
  X.toFinset.filter fun a => ¬Star X δ a

def marks (δ : ℝ) (t : Tile) : List Pt :=
  if payment t < threshold δ then [] else t.sectors.map Sector.x

private theorem marks_length {t : Tile} (ht : t.EmptyCircle X) (hd : 0 < δ) :
    threshold δ*((marks δ t).length:ℝ) ≤ 3*payment t := by
  unfold marks
  split
  · simp only [List.length_nil,Nat.cast_zero,mul_zero]
    exact mul_nonneg (by norm_num) (payment_nonneg ht)
  rename_i hx
  have h₃ : (t.sectors.length:ℝ) ≤ 3 := by cases t <;> norm_num [Tile.sectors]
  rw [List.length_map]
  exact (mul_le_mul_of_nonneg_left h₃ (threshold_pos hd).le).trans
    (by linarith only [not_lt.mp hx])

private theorem marks_sum (T : List Tile) (ht : ∀ t ∈ T, t.EmptyCircle X) (hd : 0 < δ) :
    threshold δ*((T.flatMap (marks δ)).length:ℝ) ≤ 3*(T.map payment).sum := by
  induction T with
  | nil => simp
  | cons t T ih =>
    rw [List.flatMap_cons,List.length_append,Nat.cast_add,List.map_cons,List.sum_cons,
      mul_add,mul_add]
    exact add_le_add (marks_length (ht t List.mem_cons_self) hd)
      (ih (fun u hu => ht u (List.mem_cons_of_mem t hu)))

private theorem dependable (H : M.Valid X) (ha : a ∉ M.tiles.flatMap (marks δ))
    {s : Sector} (hs : s ∈ M.sectors) (hx : s.x = a) : reliable X δ s := by
  obtain ⟨t,ht,hs'⟩ := List.mem_flatMap.mp hs
  apply low_payment (H.triangles t ht) _ s hs'
  by_contra hf
  apply ha
  exact List.mem_flatMap.mpr ⟨t,ht,by
    rw [marks,if_neg hf]
    exact List.mem_map.mpr ⟨s,hs',hx⟩⟩

theorem unmarked_star (H : M.Valid X) (hs : Loose X) (hx : a ∈ X)
    (ha : a ∉ M.tiles.flatMap (marks δ)) : Star X δ a := by
  constructor
  · have he : ∃ s ∈ M.sectors, s.x = a := by
      by_contra! h
      have hv := H.fans.angle a hx
      rw [← list_vsum,List.sum_eq_zero] at hv
      · norm_num at hv
      intro y hy
      obtain ⟨s,hs',rfl⟩ := List.mem_map.mp hy
      exact if_neg (Ne.symm (h s hs'))
    obtain ⟨s,hs',rfl⟩ := he
    have ht := (dependable H ha hs' rfl).1
    exact ⟨s.y,ht.2.1,ht.2.2.2.2.1⟩
  intro b hb h₁
  have hg := gabriel_of_bond hs hx hb h₁
  have he : (a,b) ∈ darts X M.E :=
    Fan.mem_darts.mpr ⟨hx,hb,hg.1,H.extend a hx b hb hg⟩
  obtain ⟨s,hs',he'⟩ := List.mem_map.mp (H.fans.first.mem_iff.mpr he)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he'
  exact ⟨s.z,dependable H ha hs' rfl⟩

/-- A single count controls incomplete stars and excessive strain.
There is no need to order the neighbors of an exceptional site. -/
theorem failure_count (H : M.Valid X) (hb : B.correct) (hm : Margin J)
    (hn : X.Nodup) (hs : Loose X) (hd : 0 < δ) :
    threshold δ*((failures X δ).card:ℝ) ≤ 3*delta B X := by
  have he : failures X δ ⊆ (M.tiles.flatMap (marks δ)).toFinset := by
    intro x hx
    obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hx
    exact List.mem_toFinset.mpr (Classical.byContradiction fun h =>
      h₂ (unmarked_star H hs (List.mem_toFinset.mp h₁) h))
  have ht := (Finset.card_le_card he).trans (List.toFinset_card_le _)
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ht) (threshold_pos hd).le).trans
    ((marks_sum M.tiles H.triangles hd).trans
      (mul_le_mul_of_nonneg_left (payment_sum H hb hm hn hs) (by norm_num)))

end Window

end PlanarLJ.Cap
