import CapProof
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap

namespace Touch

/-- On the semicircle facing b, the point over the horizontal midpoint
of a and b lies in the closed disc about b. -/
theorem arc {a b : Pt} {r : ℝ} (hr : 0 < r) (hd : d2 a b ≤ 4*r^2) :
    ∃ (t : ℝ) (p : ℝ → Pt), t ≤ r ∧ Continuous p ∧ p r = (a.1+r,a.2) ∧
      d2 (p t) b ≤ r^2 ∧ ∀ u ∈ Set.Icc t r, d2 (p u) a = r^2 := by
  let t := (b.1-a.1)/2
  let s : ℝ := if a.2 ≤ b.2 then 1 else -1
  let p := fun u : ℝ => (a.1+u,a.2+s*Real.sqrt (r^2-u^2))
  have h : t^2+((b.2-a.2)/2)^2 ≤ r^2 := by
    unfold t
    simp only [d2,csub,norm2,dot] at hd
    linarith
  have h₁ : 0 ≤ r^2-t^2 := by linarith [sq_nonneg ((b.2-a.2)/2)]
  have ht : -r ≤ t ∧ t ≤ r := by constructor <;> nlinarith
  refine ⟨t,p,ht.2,by unfold p; fun_prop,by simp [p],?_,?_⟩
  · let v := Real.sqrt (r^2-t^2)
    have hv : v^2 = r^2-t^2 := Real.sq_sqrt h₁
    have h₂ : |b.2-a.2| ≤ 2*v := by
      apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))).mp
      rw [sq_abs]
      linarith
    have h₃ : (s*v-(b.2-a.2))^2 ≤ v^2 := by
      apply sq_le_sq'
      · unfold s
        split <;> linarith [abs_le.mp h₂]
      unfold s
      split <;> linarith [abs_le.mp h₂]
    have he : d2 (p t) b = t^2+(s*v-(b.2-a.2))^2 := by
      simp only [p,v,d2,csub,norm2,dot,t]
      ring
    rw [he]
    linarith
  intro u hu
  have hf := Real.sq_sqrt (sub_nonneg.mpr (sq_le_sq' (ht.1.trans hu.1) hu.2))
  simp only [p,d2,csub,norm2,dot,add_sub_cancel_left]
  unfold s
  split <;> linarith

end Touch

/-- A finite disc union with an intersecting pair has an exposed point
common to two distinct boundary circles. Repetitions of centres are allowed. -/
theorem two_contacts {Z : Config ℝ} {r : ℝ} (hr : 0 < r) {x y : Pt}
    (hx : x ∈ Z) (hy : y ∈ Z) (hn : x ≠ y) (hd : d2 x y ≤ 4*r^2) :
    ∃ p a b : Pt, a ∈ Z ∧ b ∈ Z ∧ a ≠ b ∧ d2 p a = r^2 ∧ d2 p b = r^2 ∧
      ∀ z ∈ Z, r^2 ≤ d2 p z := by
  classical
  let A := Z.toFinset.filter fun a => ∃ b ∈ Z, a ≠ b ∧ d2 a b ≤ 4*r^2
  have hx' : x ∈ A := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hx,y,hy,hn,hd⟩
  obtain ⟨a,ha,hm⟩ := A.exists_max_image Prod.fst ⟨x,hx'⟩
  obtain ⟨ha,b,hb,hab,hd⟩ := Finset.mem_filter.mp ha
  obtain ⟨t,p,ht,hp,hpr,hpt,harc⟩ := Touch.arc hr hd
  let T := Z.toFinset.erase a
  have hne : T.Nonempty := ⟨b,Finset.mem_erase.mpr ⟨hab.symm,List.mem_toFinset.mpr hb⟩⟩
  let f := fun u => T.inf' hne (d2 (p u))
  have hf : Continuous f := by
    apply Continuous.finset_inf'_apply (f := fun z u => d2 (p u) z) hne
    intro z _
    unfold d2 norm2 dot csub
    fun_prop
  have h₁ : f t ≤ r^2 := (Finset.inf'_le (d2 (p t))
    (Finset.mem_erase.mpr ⟨hab.symm,List.mem_toFinset.mpr hb⟩)).trans hpt
  have h₂ : r^2 ≤ f r := by
    apply Finset.le_inf'
    intro z hz
    obtain ⟨hz',hz⟩ := Finset.mem_erase.mp hz
    rw [hpr]
    by_contra! h
    have hd' : d2 z a ≤ 4*r^2 := by
      simp only [d2,norm2,dot,csub] at h ⊢
      nlinarith [sq_nonneg (2*r+a.1-z.1),sq_nonneg (a.2-z.2)]
    have hu := hm z (Finset.mem_filter.mpr ⟨hz,a,List.mem_toFinset.mp ha,hz',hd'⟩)
    simp only [d2,norm2,dot,csub] at h
    nlinarith [sq_nonneg (a.2-z.2)]
  obtain ⟨u,hu,he⟩ := intermediate_value_Icc ht hf.continuousOn
    (show r^2 ∈ Set.Icc (f t) (f r) from ⟨h₁,h₂⟩)
  obtain ⟨c,hc,he'⟩ := Finset.exists_mem_eq_inf' hne (d2 (p u))
  obtain ⟨hc',hc⟩ := Finset.mem_erase.mp hc
  refine ⟨p u,a,c,List.mem_toFinset.mp ha,List.mem_toFinset.mp hc,hc'.symm,harc _ hu,
    he'.symm.trans he,?_⟩
  intro z hz
  by_cases h : z = a
  · exact h.symm ▸ (harc u hu).ge
  exact he.ge.trans (Finset.inf'_le _ (Finset.mem_erase.mpr ⟨h,List.mem_toFinset.mpr hz⟩))

end PlanarLJ.Cap
