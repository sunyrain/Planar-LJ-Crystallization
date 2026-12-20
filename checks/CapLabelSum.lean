import CapFaceBuild
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap

variable {X : Config ℝ} {t u : Triple} {N : ℕ} {p x : Pt}

theorem face_index (hx : x ∈ openFace N p t.1 t.2.1 t.2.2) : 0 < N := by
  by_contra! hn
  have hz : N = 0 := by omega
  subst N
  have hh := hx.1
  simp [leftOf,relocate,natR_real,scale,cross,csub] at hh

theorem face_unique (hw : Wide X) (ht : t ∈ triples X) (hu : u ∈ triples X)
    (hx : x ∈ openFace N p t.1 t.2.1 t.2.2)
    (hy : x ∈ openFace N p u.1 u.2.1 u.2.2) : t = u := by
  have hn := face_index (t := t) hx
  obtain ⟨gt,ta,tb⟩ := mem_triples.mp ht
  obtain ⟨gu,ua,ub⟩ := mem_triples.mp hu
  obtain ⟨a,b,c⟩ := sameTriple hw gt gu
    ⟨pullLeft realField hn hx.1,pullLeft realField hn hx.2.1,pullLeft realField hn hx.2.2⟩
    ⟨pullLeft realField hn hy.1,pullLeft realField hn hy.2.1,pullLeft realField hn hy.2.2⟩
    ta tb ua ub
  exact Prod.ext a (Prod.ext b c)

theorem face_witness (ht : t ∈ triples X)
    (hx : x ∈ openFace N p t.1 t.2.1 t.2.2) :
    labelWitness Real.sqrt N p X x (sixth (csub t.2.1 t.1)) := by
  obtain ⟨⟨ha,hb,hc,ho,h₁,h₂,h₃⟩,hu,hv⟩ := mem_triples.mp ht
  exact ⟨t.1,ha,t.2.1,hb,t.2.2,hc,hu,hv,ho,h₁,h₂,h₃,hx.1,hx.2.1,hx.2.2,rfl⟩

/-- A pointwise equality for the chosen label including the complement
of all open faces. No boundary null-set argument is needed. -/
theorem label_sum_map {A : Type*} [AddCommMonoid A] (φ : Pt → A) (hφ : φ origin = 0)
    (hw : Wide X) (N : ℕ) (p x : Pt) :
    φ (label Real.sqrt N p X x) = ∑ t ∈ triples X,
      (openFace N p t.1 t.2.1 t.2.2).indicator (fun _ => φ (sixth (csub t.2.1 t.1))) x := by
  classical
  by_cases h : ∃ y, labelWitness Real.sqrt N p X x y
  · obtain ⟨_,a,ha,b,hb,c,hc,hu,hv,ho,h₁,h₂,h₃,h₄,h₅,h₆,_⟩ := h
    have ht : (a,b,c) ∈ triples X :=
      mem_triples.mpr ⟨⟨ha,hb,hc,ho,h₁,h₂,h₃⟩,hu,hv⟩
    have hx : x ∈ openFace N p a b c := ⟨h₄,h₅,h₆⟩
    rw [Finset.sum_eq_single_of_mem _ ht,Set.indicator_of_mem hx,
      labelAt realField (face_index (t := (a,b,c)) hx) hw (face_witness ht hx)]
    intro u hu hne
    exact Set.indicator_of_notMem (fun h' => hne (face_unique hw hu ht h' hx)) _
  rw [label,dif_neg h,hφ]
  symm
  apply Finset.sum_eq_zero
  intro t ht
  exact Set.indicator_of_notMem (fun hx => h ⟨_,face_witness ht hx⟩) _

theorem label_sum (hw : Wide X) (N : ℕ) (p x : Pt) :
    asComplex (label Real.sqrt N p X x) = ∑ t ∈ triples X,
      (openFace N p t.1 t.2.1 t.2.2).indicator
        (fun _ => asComplex (sixth (csub t.2.1 t.1))) x :=
  label_sum_map asComplex rfl hw N p x

end PlanarLJ.Cap
