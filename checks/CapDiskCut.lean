import CapDiskRow
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Count
open Push


namespace Disk

variable {B : Bulk ℝ} {X : Config ℝ} {m : ℕ} {x : Pt}

private theorem pack (hs : PlanarLJ.Analysis.Sep (1/2) X) (h : 0 < m)
    (hx : ∀ p ∈ X, len x p ≤ 2*m) :
    (X.length : ℝ) ≤ (12*(m:ℝ))^2 := by
  have hh := countDisk (by norm_num : (0:ℝ)<1/2) hs x (4*m) (by omega) (by
    intro p hp
    rw [natR_real,← len_sq]
    push_cast
    exact pow_le_pow_left₀ (show 0 ≤ len x p from Real.sqrt_nonneg _) (by linarith only [hx p hp]) _)
  have hh' : (X.length : ℝ) ≤ 3*(4*(m:ℝ))*(3*(4*m)) := by exact_mod_cast hh
  exact hh'.trans_eq (by ring)

private theorem total (hs : PlanarLJ.Analysis.Sep (1/2) X) (h : 0 < m) (x : Pt) :
    bank X x (2*m) ≤ 288*(m:ℝ)^2 := by
  obtain ⟨Y,Z,hp,hy,hz⟩ := PlanarLJ.Analysis.partition X (fun p => len x p ≤ 2*m)
  have hc := pack (sepPart hs hp).1 h hy
  have h₁ := sumCompare Y (fun p => stock (2*m-len x p)) (fun _ => (2:ℝ))
    (fun p _ => (stock_bounds _).2)
  rw [sumConst,natR_real] at h₁
  have h₂ := vsumCongr Z (f := fun p => stock (2*m-len x p)) (g := fun _ => 0)
    (fun q hq => if_neg (show ¬0 ≤ 2*m-len x q by linarith only [hz q hq]))
  rw [bank,vsumPerm hp,appendSum,h₂,sum_zero,add_zero]
  linarith only [hc,h₁]

/-- Among the m successive radii m+1 through 2m, one spends at
most the average available credit. -/
theorem choose_radius (hs : PlanarLJ.Analysis.Sep (1/2) X) (h : 0 < m) (x : Pt) :
    ∃ r : ℝ, (m:ℝ) ≤ r ∧ r+1 ≤ 2*m ∧
      bank X x (r+1) - bank X x r ≤ 288*m := by
  let f := fun i : ℕ => bank X x ((m:ℝ)+i)
  have hi : 0 ≤ f 0 := (sum_zero X).symm.le.trans
    (sumCompare _ _ _ fun _ _ => (stock_bounds _).1)
  have hf : f m ≤ 288*(m:ℝ)^2 := by
    rw [show f m = bank X x (2*m) by unfold f; rw [two_mul]]
    exact total hs h x
  by_contra! hh
  have he := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr h.ne')
    (f := fun _ => 288*(m:ℝ)) (g := fun i => f (i+1) - f i) (by
      intro i hi'
      have hl : (i:ℝ)+1 ≤ m := by
        exact_mod_cast (show i+1 ≤ m from Finset.mem_range.mp hi')
      have hu := hh ((m:ℝ)+i) (le_add_of_nonneg_right (Nat.cast_nonneg _))
        (by linarith only [hl])
      simpa only [f,Nat.cast_succ,add_assoc] using hu)
  rw [Finset.sum_range_sub,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at he
  linarith only [hi,hf,he]

theorem cut (hb : B.correct) (hs : PlanarLJ.Analysis.Sep (1/2) X) (h : 0 < m) (x : Pt) :
    ∃ Y Z : Config ℝ, X.Perm (Y ++ Z) ∧ (∀ p ∈ X, len x p ≤ m → p ∈ Y) ∧
      √(Y.length : ℝ) ≤ 12*m ∧ -coupling B Y Z ≤ 5760000*m := by
  obtain ⟨r,h₁,h₂,h₃⟩ := choose_radius hs h x
  obtain ⟨Y,Z,hp,hy,hz⟩ := PlanarLJ.Analysis.partition X (fun p => len x p ≤ r+1)
  obtain ⟨hY,hZ,_⟩ := sepPart hs hp
  refine ⟨Y,Z,hp,?_,?_,?_⟩
  · intro p hp' hl
    exact (List.mem_append.mp (hp.mem_iff.mp hp')).resolve_right
      fun h' => hz p h' ((hl.trans h₁).trans (le_add_of_nonneg_right zero_le_one))
  · exact Real.sqrt_le_iff.mpr ⟨by positivity,pack hY h (fun p he => (hy p he).trans h₂)⟩
  have hi := interaction hb hZ hp hy (fun p he => lt_of_not_ge (hz p he))
  linarith only [hi,h₃]

end Disk

end PlanarLJ.Cap.Count
