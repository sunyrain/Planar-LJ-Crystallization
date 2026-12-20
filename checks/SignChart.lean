import SignClip
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

namespace Interpolation

def estimate (B : Bulk ℝ) (b : Bool) (j : ℕ) (s : ℝ) :=
  lapJet B b j s + trigModel B b false j s

variable {B : Bulk ℝ} {p : ProfileJet} {C : Chart} {s : ℝ}

theorem estimate_diff (hb : B.correct) (b : Bool) (j : ℕ) (hs : 0 < s) :
    HasDerivAt (estimate B b j) (estimate B b (j+1) s) s :=
  (lapJet_diff hb b j hs).fun_add (Wave.trigModel_diff B b false j s)

theorem Chart.info (hc : C.check = true) :
    0 < markAt C.l ∧ markAt C.l ≤ C.center ∧ C.center ≤ markAt C.r ∧
    markAt C.r ≤ 30 ∧ 2 < C.d := by
  have h := of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hc).1).1
  obtain ⟨hl,hlr,hr,hd⟩ := h
  have he := mark_mono.mpr hlr
  have hu := mark_mono.mpr hr
  refine ⟨by unfold markAt; positivity,by unfold center; linarith only [he],
    by unfold center; linarith only [he],hu.trans (by norm_num [markAt]),hd⟩

theorem Chart.term_ok (hb : B.correct) (hc : C.check = true) (j : ℕ) :
    (C.term j).Holds (estimate B C.b j C.center) := by
  obtain ⟨hl,hlc,hcr,hr,_⟩ := Chart.info hc
  have hm : (midB C.l C.r).Holds C.center := midB_ok _ _
  have hp := hl.trans_le hlc
  have he := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hc).1).2
  have hh : (lapJetB C.b j (midB C.l C.r) C.depth).1 = true := by
    change (lapJetB C.b 0 (midB C.l C.r) C.depth).1 = true at he
    simp only [lapJetB] at he ⊢
    exact he
  exact (lapJet_ok hb C.b j hp hm hh).add
    (trigJet_ok hb C.b false j (by rw [abs_of_pos hp]; exact hcr.trans hr) hm)

theorem Chart.error_ok (hb : B.correct) (hc : C.check = true) (hs : markAt C.l ≤ s) :
    |estimate B C.b C.d s| ≤ BallR.grid C.error.mag := by
  obtain ⟨hl,hlc,hcr,hr,_⟩ := Chart.info hc
  have h₁ := lapBound_ok hb C.b C.d hl hs (atB_ok C.l) (Bool.and_eq_true_iff.mp hc).2
  have h₂ := trigBound_ok hb C.b false C.d
    (by rw [abs_of_pos hl]; exact (hlc.trans hcr).trans hr) hs (atB_ok C.l)
  apply (abs_add_le _ _).trans
  have hgrid (u v : ℕ) : BallR.grid (BallR.exactGrid (u+v)).mag =
      BallR.grid u+BallR.grid v := by
    have he (w : ℕ) : (BallR.exactGrid w).mag = w := by simp [BallR.exactGrid,BallR.mag]
    rw [he,BallR.grid,BallR.grid,BallR.grid,Nat.cast_add,add_div]
  rw [error,hgrid]
  exact add_le_add h₁ h₂

def Chart.preview (C : Chart) (a : BallR) (j : ℕ) :=
  taylorB (fun k => C.term (j+k)) C.error (C.d-j) (a.sub (midB C.l C.r))

theorem Chart.preview_ok (hb : B.correct) (hc : C.check = true)
    (hs : s ∈ Set.Icc (markAt C.l) (markAt C.r))
    (j : ℕ) (hj : j < C.d) {a : BallR} (ha : a.Holds s) :
    (C.preview a j).Holds (estimate B C.b j s) := by
  obtain ⟨hl,hlc,_,_,_⟩ := Chart.info hc
  have hx : (a.sub (midB C.l C.r)).Holds (s-C.center) := ha.sub (midB_ok _ _)
  refine taylorB_ok (p := fun i => estimate B C.b (j+i)) (hl.trans_le hlc)
    (hl.trans_le hs.1) (Nat.sub_pos_of_lt hj) (fun i _ ht => estimate_diff hb _ _ ht)
    (fun i _ => Chart.term_ok hb hc (j+i)) ?_ hx
  intro t ht
  dsimp only
  rw [Nat.add_sub_of_le hj.le]
  exact Chart.error_ok hb hc (le_trans (le_min hlc hs.1) ht.1)

theorem chart_jet (hb : B.correct) (hp : Tracks B p) {C : Chart}
    (hc : C.check = true) {s : ℝ} (hs : s ∈ Set.Icc (markAt C.l) (markAt C.r))
    (j : ℕ) (hj : j ≤ 2) {a : BallR} (ha : a.Holds s) :
    (C.jet a j).Holds (p C.b false j s) := by
  obtain ⟨hl,hlc,hcr,hr,hd⟩ := Chart.info hc
  apply (Chart.preview_ok hb hc hs j (hj.trans_lt hd) ha).expand
  have hv := waveErr_ok hl.le ((hlc.trans hcr).trans hr) (atB_ok C.l) j
  exact (le_div_iff₀ BallR.positive).mp ((hp C.b false j s hj (hl.trans_le hs.1)).trans
    ((wave_anti j hs.1).trans hv))

end Interpolation

end PlanarLJ.Spectral
