import GlueUnion
open PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction
noncomputable section
namespace PlanarLJ.RealCheck


open Classical

theorem cell_count {B : Bulk ℝ} {ν : Pt} {l : ℝ} {X : Config ℝ}
    (hu : unit ν) (hl : 100 ≤ l) (hc : admissibleCell B Real.sqrt ν l X) :
    (X.length : ℝ) ≤ 144*l^2 := by
  obtain ⟨u,hu',hl',hh⟩ := nearNat realField (show 1 ≤ 2*l by linarith)
  have h := cellCard hu (by linarith : 0 < l) u hu' hl' hc
  have ht : (X.length:ℝ) ≤ 3*u*(3*u) := by exact_mod_cast h
  rw [natR_real] at hh
  nlinarith [show 0 ≤ (u:ℝ) by positivity]

def cornerBox (ν : Pt) (m y : ℝ) (x : Pt) : Prop :=
  (-2*m ≤ dot x ν ∧ dot x ν ≤ 2*m) ∧ (y-m ≤ cross ν x ∧ cross ν x ≤ y+m)

theorem corner_cap {ν : Pt} (hu : unit ν) {m : ℕ} (hm : 0 < m) (y : ℝ) :
    Cap (cornerBox ν m y) ((3*(6*m))*(3*(6*m))) := by
  intro X hX hx
  let p := coord ν (y,0)
  have hn : dot p ν = 0 := congrArg Prod.snd (coord_sq hu (y,0))
  have ht : cross ν p = y := (coord_fst ν p).symm.trans
    (congrArg Prod.fst (coord_sq hu (y,0)))
  apply countDisk (by norm_num : (0:ℝ) < 1/2) hX p (6*m) (by omega)
  intro x hh
  rw [← frame hu]
  simp only [hn,ht,natR_real]
  push_cast
  obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := hx x hh
  nlinarith only [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b),
    mul_nonneg (sub_nonneg.mpr c) (sub_nonneg.mpr d),sq_nonneg (m:ℝ)]

theorem corner_total {B : Bulk ℝ} {ν : Pt} {l : ℝ} {X : Config ℝ} {m : ℕ}
    (hu : unit ν) (hg : GlueSize l m) (hc : admissibleCell B Real.sqrt ν l X) :
    vsum X (fun x => fixedCut (corner ν l m x)) ≤ 14904*(m:ℝ)^2 := by
  let q := fun x => decide (corner ν l (m:ℝ) x)
  have hm : 0 < m := by exact_mod_cast (show (0:ℝ) < m by linarith [hg.mlo])
  have hf : Sep (1/2) (X.filter q) := by
    refine ⟨hc.1.filter _,?_⟩
    intro x hx y hy
    exact (cellSep hc).2 _ (List.mem_filter.mp hx).1 _ (List.mem_filter.mp hy).1
  have h := capOr (corner_cap hu hm (-l/2)) (corner_cap hu hm (l/2)) _ hf (by
    intro x hx
    obtain ⟨hx',h⟩ := List.mem_filter.mp hx
    obtain ⟨hn,ht⟩ := of_decide_eq_true h
    have hy := (hc.2.1 x hx').2
    have h₀ := hg.mlo
    rcases ht with h|h
    · left
      refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> linarith [hy.1,hy.2]
    right
    refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> linarith [hy.1,hy.2])
  have hv := natOrder (R:=ℝ) h
  rw [natR_real,natR_real] at hv
  push_cast at hv
  unfold fixedCut
  rw [sumFiltered, sumConst,natR_real]
  change ((X.filter q).length:ℝ)*23 ≤ _
  linarith only [hv]

theorem ends_total (N : ℕ) :
    (∑ i ∈ stripIds N, fixedCut (¬central N i)) ≤ 92 := by
  let E : Finset CopyId := ({-(N:ℤ),(N:ℤ)} : Finset ℤ) ×ˢ Finset.univ
  have ht : (stripIds N).filter (fun i => ¬central N i) ⊆ E := by
    intro i hi
    obtain ⟨hi,h⟩ := Finset.mem_filter.mp hi
    have h' := mem_stripIds.mp hi
    unfold central at h
    simp [E]
    omega
  have h4 : E.card ≤ 4 := by
    have hh : ({-(N:ℤ),(N:ℤ)} : Finset ℤ).card ≤ 2 := by
      simpa using Finset.card_insert_le (-(N:ℤ)) ({(N:ℤ)} : Finset ℤ)
    simp [E]
    omega
  have h₀ := (Finset.card_le_card ht).trans h4
  have hef : (∑ i ∈ stripIds N, fixedCut (¬central N i)) =
      ∑ _i ∈ (stripIds N).filter (fun i => ¬central N i), (23:ℝ) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : central N i <;> simp [fixedCut,h]
  rw [hef,Finset.sum_const,nsmul_eq_mul]
  have he : (((stripIds N).filter (fun i => ¬central N i)).card:ℝ) ≤ 4 := by exact_mod_cast h₀
  linarith

end PlanarLJ.RealCheck
