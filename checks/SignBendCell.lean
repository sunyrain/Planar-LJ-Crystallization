import SignBendScalar
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

namespace Interpolation

namespace Bend

open Laplace

/-- The perturbation of the infinite series is needed only in the constant
coefficient. The slope is a derivative of the explicit finite estimate. -/
def approximate (C : Chart) (c a : BallR) (j : ℕ) : Form :=
  ⟨C.jet c j,C.preview a (j+1)⟩

variable {B : Bulk ℝ} {p : ProfileJet} {C : Chart} {s m : ℝ} {c a : BallR}

theorem approximate_ok (hb : B.correct) (hp : Tracks B p) (hc : C.check = true)
    (hd : 3 < C.d) (hm : c.Holds m)
    (hi : ∀ x ∈ Set.uIcc m s, x ∈ Set.Icc (markAt C.l) (markAt C.r))
    (ha : ∀ x ∈ Set.uIcc m s, a.Holds x) (j : ℕ) (hj : j ≤ 2) :
    (approximate C c a j).Holds (s-m) (p C.b false j s) := by
  obtain ⟨hl,hlc,hcr,hr,_⟩ := Chart.info hc
  have ht := hi s Set.right_mem_uIcc
  have hd' : j+1 < C.d := by omega
  have he : (Form.mk (C.preview c j) (C.preview a (j+1))).Holds (s-m)
      (estimate B C.b j s) :=
    Form.mean (fun x hx => estimate_diff hb C.b j (hl.trans_le (hi x hx).1))
      (Chart.preview_ok hb hc (hi m Set.left_mem_uIcc) j (hj.trans_lt (by omega)) hm)
      (fun x hx => Chart.preview_ok hb hc (hi x hx) _ hd' (ha x hx))
  apply he.widen
  have hv := waveErr_ok hl.le ((hlc.trans hcr).trans hr) (atB_ok C.l) j
  exact (le_div_iff₀ BallR.positive).mp ((hp C.b false j s hj (hl.trans_le ht.1)).trans
    ((wave_anti j ht.1).trans hv))

def curve (c a : BallR) (f : ℕ → Form) : BallR :=
  let h := a.sub c
  let x : Form := ⟨c,BallR.constant 1⟩
  let y : Form := ⟨BallR.constant 2,BallR.constant 0⟩
  let z := x.scale rhoB
  let w := ((x.mul (f 2) h).add
    ((y.sub (z.scale (BallR.constant 2))).mul (f 1) h)).add
      (((z.sub y).scale rhoB).mul (f 0) h)
  ((((weight c a).scale unitB).mul w h).sub (charge c a)).eval h

theorem curve_ok (hb : B.correct) (hm : c.Holds m)
    (hp : ∀ x ∈ Set.uIcc m s, 0 < x ∧ x ≤ 30) (ha : ∀ x ∈ Set.uIcc m s, a.Holds x)
    (hc : rootOK c = true) (hr : rootOK a = true) (hi : (root a).apart = true)
    {f : ℕ → Form} (hf : ∀ j ≤ 2, (f j).Holds (s-m) (p false false j s)) :
    (curve c a f).Holds (shortCurve B p s) := by
  have hu := (ha s Set.right_mem_uIcc).sub hm
  have hx : (Form.mk c (BallR.constant 1)).Holds (s-m) s :=
    ⟨_,_,hm,BallR.one,by ring⟩
  have ht : (BallR.constant 2).Holds 2 := by simpa using BallR.nat 2
  have hy : (Form.mk (BallR.constant 2) (BallR.constant 0)).Holds (s-m) 2 :=
    ⟨_,_,ht,BallR.zero,by ring⟩
  have hz := hx.scale rho_ok
  have hw := ((hx.mul (hf 2 le_rfl) hu).add
    ((hy.sub (hz.scale ht)).mul (hf 1 (by decide)) hu)).add
      (((hz.sub hy).scale rho_ok).mul (hf 0 (by decide)) hu)
  have hv := weight_ok hm (fun x h => ⟨(hp x h).1.le,(hp x h).2⟩) ha
  have hq := charge_ok hm (fun x h => (hp x h).1) ha hc hr hi
  have he := ((((hv.scale (unit_ok hb)).mul hw hu).sub hq).eval hu)
  convert he using 1
  unfold shortCurve
  ring

def cell (C : Chart) (l r : ℕ) :=
  let c := midB l r
  let a := clip l r
  rootOK c && rootOK a && (root a).apart && (curve c a (approximate C c a)).pos

theorem cell_ok (hb : B.correct) (hp : Tracks B p) (hc : C.check = true)
    (hd : 3 < C.d) (hb' : C.b = false) {l r : ℕ} (hl : C.l ≤ l) (hr : r ≤ C.r)
    (he : cell C l r = true) (hs : s ∈ Set.Icc (markAt l) (markAt r)) :
    0 < shortCurve B p s := by
  simp only [cell,Bool.and_eq_true_iff] at he
  obtain ⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩ := he
  let m := (markAt l+markAt r)/2
  have hm : m ∈ Set.Icc (markAt l) (markAt r) := by
    unfold m
    constructor <;> linarith only [hs.1,hs.2]
  have hi : ∀ x ∈ Set.uIcc m s, x ∈ Set.Icc (markAt C.l) (markAt C.r) :=
    fun _ hx => Set.Icc_subset_Icc (mark_mono.mpr hl) (mark_mono.mpr hr)
      (Set.uIcc_subset_Icc hm hs hx)
  have ha : ∀ x ∈ Set.uIcc m s, (clip l r).Holds x :=
    fun _ hx => clip_ok (Set.uIcc_subset_Icc hm hs hx)
  obtain ⟨h₅,_,_,h₆,_⟩ := Chart.info hc
  have ht : ∀ x ∈ Set.uIcc m s, 0 < x ∧ x ≤ 30 :=
    fun x hx => ⟨h₅.trans_le (hi x hx).1,(hi x hx).2.trans h₆⟩
  have hj := approximate_ok hb hp hc hd (midB_ok l r) hi ha
  rw [hb'] at hj
  exact BallR.Holds.pos (curve_ok hb (midB_ok l r) ht ha h₁ h₂ h₃ hj) h₄

end Bend

end Interpolation

end PlanarLJ.Spectral
