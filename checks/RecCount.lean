import RecAssembly
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Recovery
open Classical
variable {B : Bulk ℝ} {P : Poly} {T : ℝ}

variable {S : Finset Pt}
def onGrid (B : Bulk ℝ) (S : Finset Pt) := ∀ x ∈ S, Lattice B.b x

theorem sep_grid (hb : B.correct) (h : onGrid B S) :
    PlanarLJ.Analysis.Sep (1/2) S.toList := by
  refine ⟨Finset.nodup_toList _,?_⟩
  intro x hx y hy hn
  linarith only [latticeSep hb.2.1 (h x (Finset.mem_toList.mp hx)) (h y (Finset.mem_toList.mp hy)) hn]

theorem rectangle_count (hb : B.correct) (h : onGrid B S)
    {ν : Pt} (hu : unit ν) (n t : ℝ) {a : ℝ} (ha : 1 ≤ a)
    (hall : ∀ x ∈ S, |dot x ν-n| ≤ a ∧ |cross ν x-t| ≤ a) :
    (S.card:ℝ) ≤ 576*a^2 := by
  obtain ⟨m,hm,hl,hh⟩ := nearNat realField (show 1 ≤ 4*a by linarith)
  rw [natR_real] at hl hh
  let p := coord ν (t,n)
  have h1 : dot p ν = n := congrArg Prod.snd (coord_sq hu (t,n))
  have h2 : cross ν p = t := (coord_fst ν p).symm.trans
    (congrArg Prod.fst (coord_sq hu (t,n)))
  have hc := countDisk (by norm_num : (0:ℝ) < 1/2) (sep_grid hb h) p m hm (by
    intro x hx
    obtain ⟨hx1,hx2⟩ := hall x (Finset.mem_toList.mp hx)
    rw [distSymm,← frame hu]; dsimp only; rw [h1,h2,natR_real]
    have h₁ := pow_le_pow_left₀ (abs_nonneg _) hx1 2
    have h₂ := pow_le_pow_left₀ (abs_nonneg _) hx2 2
    rw [sq_abs] at h₁ h₂
    linarith only [h₁,h₂,sq_nonneg a,pow_le_pow_left₀ (by linarith : 0 ≤ 4*a) hl 2])
  rw [Finset.length_toList] at hc
  have hf : (S.card:ℝ) ≤ 3*m*(3*m) := by exact_mod_cast hc
  linarith only [hf,pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ m) hh 2]

/-- Charge each site to any eligible index. Multiple eligible choices
are harmless and no ordering of the sites is used. -/
theorem charge_cover {ι : Type} {I : Finset ι} {f : Pt → ℝ}
    (E : ι → Pt → Prop) (w : ι → ℝ) (hw : ∀ i ∈ I, 0 ≤ w i)
    (bound : ∀ x ∈ S, ∃ i ∈ I, E i x ∧ f x ≤ w i) :
    (∑ x ∈ S, f x) ≤ ∑ i ∈ I, ((S.filter (E i)).card:ℝ)*w i := by
  have h (x) (hx : x ∈ S) : f x ≤ ∑ i ∈ I, if E i x then w i else 0 := by
    obtain ⟨i,hi,he,hl⟩ := bound x hx
    apply hl.trans
    exact le_trans (by simp [he]) (Finset.single_le_sum
      (f := fun j => if E j x then w j else 0) (fun j hj => by dsimp only; split; exact hw j hj; exact le_rfl) hi)
  apply (Finset.sum_le_sum h).trans
  rw [Finset.sum_comm]
  simp [← Finset.sum_filter]

theorem cover_card {ι : Type} {I : Finset ι} (E : ι → Pt → Prop)
    (bound : ∀ x ∈ S, ∃ i ∈ I, E i x) :
    (S.card:ℝ) ≤ ∑ i ∈ I, ((S.filter (E i)).card:ℝ) := by
  simpa using charge_cover (S := S) (I := I) (f := fun _ => 1) E (fun _ => 1)
    (fun _ _ => zero_le_one) (by
      intro x hx
      obtain ⟨i,hi,he⟩ := bound x hx
      exact ⟨i,hi,he,le_rfl⟩)

variable {J : ℕ} {ε : ℝ} {D : Layout B P J ε}
namespace Layout.Placement
variable (A : D.Placement T) {i j : Slot P} {x y : Pt}

variable {I : Finset (Slot P)}

theorem covered (h : x ∈ S) (ho : x ∉ A.keep I S) :
    ∃ i ∈ I, A.box i x := by
  by_contra! he
  exact ho (A.kept.mpr ⟨h,he⟩)

theorem box_count (hb : B.correct) (hs : onGrid B S) (i : Slot P) :
    ((S.filter (A.box i)).card:ℝ) ≤ 576*(D.p i.1).l^2 := by
  apply rectangle_count hb (fun x hx => hs _ (Finset.mem_filter.mp hx).1)
    (P.normal _ i.1.property) (dot (A.z i) i.1.val) (cross i.1.val (A.z i))
    (by linarith only [D.large i.1])
  intro x hx
  obtain ⟨⟨a,b⟩,c,d⟩ := (A.coordinates i x).mp (Finset.mem_filter.mp hx).2
  rw [abs_le,abs_le]
  constructor <;> constructor <;> linarith only [a,b,c,d,D.large i.1]

theorem grid_sites (hs : Stock B P T S) : onGrid B S :=
  fun x h => ((hs x).mp h).1

theorem count_change (hb : B.correct) (hs : Stock B P T S) (I : Finset (Slot P)) :
    |((A.allSites I S).card:ℝ)-S.card| ≤ (I.card:ℝ) * (576*D.L^2) := by
  have hk : A.keep I S ⊆ S := Finset.filter_subset _ _
  have hk' : A.keep I S ⊆ A.allSites I S := Finset.subset_union_left
  have hs' := Finset.card_sdiff_add_card_eq_card hk
  have hsub : ((A.keep I S).card:ℝ) ≤ (A.allSites I S).card :=
    by exact_mod_cast Finset.card_le_card hk'
  have hl : ((S \ A.keep I S).card:ℝ) ≤ (I.card:ℝ) * (576*D.L^2) := by
    apply (cover_card (I := I) A.box (by
      intro x hx
      exact A.covered (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hx).2)).trans
    rw [← nsmul_eq_mul,← Finset.sum_const]
    apply Finset.sum_le_sum
    intro i _
    have hg : onGrid B (S \ A.keep I S) :=
      fun x hx => ((hs _).mp (Finset.mem_sdiff.mp hx).1).1
    linarith only [A.box_count hb hg i,pow_le_pow_left₀ (by linarith [D.large i.1] :
      0 ≤ (D.p i.1).l) (D.bound i.1) 2]
  have hu : ((I.biUnion A.atoms).card:ℝ) ≤ (I.card:ℝ)*(576*D.L^2) := by
    have hc := Finset.card_biUnion_le (s := I) (t := A.atoms)
    apply le_trans (b := ∑ i ∈ I, ((A.atoms i).card:ℝ)) (by exact_mod_cast hc)
    rw [← nsmul_eq_mul,← Finset.sum_const]
    apply Finset.sum_le_sum
    intro i _
    unfold atoms
    rw [List.toFinset_card_of_nodup (plusNodup _ (D.p i.1).ok.1),List.length_map]
    linarith only [cell_count (P.normal _ i.1.property) (D.large i.1) (D.p i.1).ok,
      pow_le_pow_left₀ (by linarith [D.large i.1] : 0 ≤ (D.p i.1).l) (D.bound i.1) 2,sq_nonneg D.L]
  have h' : ((A.allSites I S).card:ℝ) ≤ (S.card:ℝ)+(I.biUnion A.atoms).card := by
    exact_mod_cast (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_le_card hk) _)
  rw [abs_le]
  have h'' : ((S \ A.keep I S).card:ℝ) + (A.keep I S).card = S.card := by exact_mod_cast hs'
  constructor <;> linarith only [hsub,hl,hu,h',h'']

end Layout.Placement
end PlanarLJ.Recovery
