import CapTraceEnergy
import CapCalWall
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap
namespace Count
open Smooth Classical
variable {B : Bulk ℝ} {J : KernelData B} {S : Surface ℝ} {F : ℕ → ℝ}
  {X : ℕ → Config ℝ} {h : ℕ → ℕ} {p : ℕ → Pt} {Y : ℕ → Layer} {u : Pt} {e : ℝ}
  {Λ μ : Measure Pt} {z : Pt → Pt}

open Rim Trace

private theorem shift_test {c : Pt → ℝ} (hb : B.correct) (hc : CellLaw B Real.sqrt c)
    (v n : Pt) (k : ℕ) {x : Pt} (hx : wulff c x) :
    ∃ y, wulff c y ∧ dot x (axes (Push.xy (asComplex v * Window.root6 B^k)) n)
      = dot y (axes v n) := by
  induction k generalizing x with
  | zero => exact ⟨x,hx,by rw [pow_zero,mul_one]; rfl⟩
  | succ k ih =>
    obtain ⟨y,hy,he⟩ := ih ((spinBody realField hb hc x).mpr hx)
    refine ⟨y,hy,?_⟩
    rw [← he,pow_succ,← mul_assoc]
    generalize asComplex v * Window.root6 B ^ k = a
    simp only [Push.xy,spin,axes,Window.root6,dot,cross,Complex.mul_re,Complex.mul_im]
    ring

theorem same_frame {c : Pt → ℝ} (hb : B.correct) (hc : CellLaw B Real.sqrt c)
    (hi : InteriorBound c) {v : Pt} (hv : unit v) (he : asComplex u^6 = asComplex v^6)
    (n : Pt) : supportValue c (axes u n) ≤ supportValue c (axes v n) := by
  have hp : asComplex v ≠ 0 := norm_ne_zero_iff.mp (by
    change ‖Push.asComplex v‖ ≠ 0
    rw [Window.asComplex_norm hv]; norm_num)
  have hz : (∏ i ∈ Finset.range 6, (asComplex u / asComplex v - Window.root6 B^i)) = 0 := by
    rw [Window.factor hb,div_pow,he,div_self (pow_ne_zero _ hp),sub_self]
  obtain ⟨k,_,hk⟩ := Finset.prod_eq_zero_iff.mp hz
  have ha := (div_eq_iff hp).mp (sub_eq_zero.mp hk)
  rw [mul_comm] at ha
  obtain ⟨x,hx,hx',_⟩ := support_attained hi (axes u n)
  obtain ⟨y,hy,he'⟩ := shift_test hb hc v n k hx
  rw [← ha] at he'
  exact hx'.symm.trans_le (he'.trans_le (support_lower hi hy _))

theorem phase_unit (hu : unit u) : unit (phase u) := by
  have he : ‖asComplex (phase u)‖^2 = 1 := by
    rw [phase_complex,norm_pow,show ‖asComplex u‖ = 1 from Window.asComplex_norm hu,
      one_pow,one_pow]
  rw [Complex.sq_norm,Complex.normSq_apply] at he
  exact he

theorem frame_price (hb : B.correct) (hs : S.correct B Real.sqrt)
    (hi : InteriorBound S.c) (hu : unit u) (n : Pt) :
    supportValue S.c (axes (root (phase u)) n) = supportValue S.c (axes u n) := by
  have hh := Window.unit_sixth (root_unit (phase u))
  rw [sixth_root (phase_unit hu)] at hh
  have he : asComplex u^6 = asComplex (root (phase u))^6 := (phase_complex u).symm.trans hh
  exact le_antisymm (same_frame hb hs.1 hi hu he.symm _) (same_frame hb hs.1 hi (root_unit _) he _)

end Count

end PlanarLJ.Cap
