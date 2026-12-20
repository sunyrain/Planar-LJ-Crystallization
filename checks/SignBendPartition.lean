import SignBendCell
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

namespace Interpolation

namespace Bend

open Laplace

/-- A partition with integer endpoints. Adjacent intervals share their
boundary literally, including when the length is not divisible by n. -/
def line (C : Chart) (n i : ℕ) := C.l + (C.r-C.l)*i/n

def partition (C : Chart) (n : ℕ) :=
  C.check && decide (3 < C.d ∧ C.b = false ∧ 0 < n) &&
    (List.range n).all fun i => cell C (line C n i) (line C n (i+1))

theorem locate (q : ℕ → ℕ) {n : ℕ} (hn : 0 < n) {s : ℝ}
    (hs : s ∈ Set.Icc (markAt (q 0)) (markAt (q n))) :
    ∃ i < n, s ∈ Set.Icc (markAt (q i)) (markAt (q (i+1))) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  induction k with
  | zero => exact ⟨0,Nat.zero_lt_one,hs⟩
  | succ k ih =>
    rcases le_total s (markAt (q (k+1))) with h|h
    · obtain ⟨i,hi,hm⟩ := ih (by omega) ⟨hs.1,h⟩
      exact ⟨i,hi.trans (by omega),hm⟩
    exact ⟨k+1,by omega,h,hs.2⟩

theorem partition_ok {B : Bulk ℝ} {p : ProfileJet} (hb : B.correct) (hp : Tracks B p)
    {C : Chart} {n : ℕ} (he : partition C n = true) {s : ℝ}
    (hs : s ∈ Set.Icc (markAt C.l) (markAt C.r)) :
    0 < shortCurve B p s := by
  simp only [partition,Bool.and_eq_true_iff,decide_eq_true_eq,List.all_eq_true] at he
  obtain ⟨⟨hc,hd,hb',hn⟩,hi⟩ := he
  have hl := mark_mono.mp (hs.1.trans hs.2)
  have h0 : line C n 0 = C.l := by simp [line]
  have h1 : line C n n = C.r := by rw [line,Nat.mul_div_cancel _ hn,Nat.add_sub_of_le hl]
  have hm : Monotone (line C n) :=
    fun _ _ h => Nat.add_le_add_left (Nat.div_le_div_right
      (Nat.mul_le_mul_left _ h)) _
  obtain ⟨i,hit,hx⟩ := locate (line C n) hn (s := s) (by rwa [h0,h1])
  exact cell_ok hb hp hc hd hb' (h0 ▸ hm (Nat.zero_le i))
    (h1 ▸ hm (show i+1 ≤ n from hit)) (hi i (List.mem_range.mpr hit)) hx

end Bend

end Interpolation

end PlanarLJ.Spectral
