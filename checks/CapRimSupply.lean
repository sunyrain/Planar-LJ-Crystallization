import CapRimTiles
noncomputable section
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
namespace PlanarLJ.Cap.Rim

section
variable {B : Bulk ℝ} {Y : Layer} {A : Frame} {ν x y c p q z v τ : Pt}
variable {R : ℝ} {m k : ℕ} {G : Gauge ν R m} {E : Set Pt} {i : Fin k}

theorem Gauge.low_out (G : Gauge ν R m)
    (h : radius ν p ≤ G.a+thickness m/3) (y : Pt) : blend G.ramp p y = y := by
  have he : G.ramp p = 1 := by
    rw [ramp,clip,min_eq_left _,max_eq_right zero_le_one]
    rw [le_sub_comm,div_le_iff₀ (thick_pos m)]
    linarith only [h]
  ext <;> simp [blend,he,plusP,scale,csub]

theorem Gauge.high_out (G : Gauge ν R m)
    (h : G.a+2*thickness m/3 ≤ radius ν p) (y : Pt) : blend G.ramp p y = p := by
  have he : G.ramp p = 0 := by
    rw [ramp,clip,max_eq_left (le_trans (min_le_right _ _) _)]
    rw [sub_nonpos,le_div_iff₀ (thick_pos m)]
    linarith only [h]
  ext <;> simp [blend,he,plusP,scale,csub]

theorem local_pair (hx : d2 x (plusP p v) ≤ accuracy m)
    (hy : d2 y (plusP (plusP p z) v) ≤ accuracy m) :
    d2 (csub y x) z ≤ 4*accuracy m := by
  have h := Window.triangleSq (csub y x) (csub (plusP (plusP p z) v) x) z
  rw [show d2 (csub y x) (csub (plusP (plusP p z) v) x) =
      d2 y (plusP (plusP p z) v) by simp only [d2,norm2,dot,plusP,csub]; ring,
    show d2 (csub (plusP (plusP p z) v) x) z = d2 x (plusP p v) by
      simp only [d2,norm2,dot,plusP,csub]; ring] at h
  linarith only [hx,hy,h]

end

section
open Classical
namespace Stock
variable {B : Bulk ℝ} {Y : Layer} {A : Frame} {ν x y c p q z τ : Pt}
variable {R : ℝ} {m k : ℕ} {G : Gauge ν R m} {E : Set Pt} {i : Fin k}
variable {T : Layout B Y E G k} {v : Fin k → Pt} (S : Stock T v) (hb : B.correct)

def fill (hb : B.correct) := (S.pieces hb).fill hb (fun i => (S.hv i).2)

/-- A site well inside a solid tile survives even if its index is
clipped. The inner and outer plateaux then give the same site. -/
theorem available (hp : Lattice B.b p) (hg : gap ν m (T.c i) p ≤ pitch m-thickness m) :
    (S.fill hb).Has (S.out i p) := by
  have h₀ : gap ν m (T.c i) p ≤ pitch m+8 := by linarith only [hg,thick_pos m]
  have h₁ : gap ν m (T.c i) (S.out i p) ≤ pitch m-4 := by
    have he := gap_step G.unit (by norm_num) (S.move hp h₀) m (T.c i)
    linarith only [he,hg,thick_lower m,Nat.cast_nonneg (α:=ℝ) m]
  obtain ⟨hy,hd⟩ := S.load i p hp h₀
  by_cases h : inSquare ν (2*G.a) (S.out i p)
  · have he : S.out i p = T.A.place (S.start i p) :=
      G.lower_plateau (S.hv i).2 hd (by change radius ν (S.out i p) ≤ _; linarith [radius_in h])
    rw [he] at h ⊢
    exact Or.inl ((S.fill hb).retain hy h)
  right
  rcases lt_or_ge (radius ν (S.out i p)) (G.a+thickness m) with ht|ht
  · exact Or.inl ((S.pieces hb).placed ((S.listed hb).mpr ⟨hp,h₀,h₁,h,ht⟩))
  right
  refine ⟨ht,?_,(T.solid i).inside _ (by linarith only [h₁,pitch_pos m])⟩
  have he : S.out i p = p := G.upper_plateau (S.hv i).2 hd
    (by change _ ≤ radius ν (S.out i p); linarith only [ht])
  rw [he]
  exact latticeToBox hp

theorem unchanged (hx : x ∈ old Y E) (hg : gap ν m (T.c i) (T.A.place x) ≤
    pitch m-8*thickness m) : (S.fill hb).Unchanged x := by
  intro y hy hxy
  change (S.fill hb).Has (T.A.place y)
  have hx' : T.A.place x ∈ (S.fill hb).kept := Finset.mem_image.mpr ⟨x,hx,rfl⟩
  have hr : radius ν (T.A.place x) ≤ G.a := (S.fill hb).old_radius hx'
  have hxy' : d2 (T.A.place y) (T.A.place x) ≤ (m:ℝ)*m := by
    rwa [T.A.iso,distSymm]
  have h₁ := gap_step G.unit (by positivity) hxy' m (T.c i)
  have h₂ := radius_step G.unit (by positivity) hxy'
  obtain ⟨p,hp,hd⟩ := (T.solid i).backward (S.hv i) hy (by
    linarith only [h₁,hg,pitch_pos m,thick_lower m,Nat.cast_nonneg (α:=ℝ) m])
  have h₃ := distance_three (S.hv i).2 hd
  rw [distSymm] at h₃
  have h₄ := gap_step G.unit (by norm_num) h₃ m (T.c i)
  have h₅ := radius_step G.unit (by norm_num) h₃
  have h₆ : gap ν m (T.c i) p ≤ pitch m-thickness m := by
    linarith only [h₁,h₄,hg,thick_lower m,Nat.cast_nonneg (α:=ℝ) m]
  obtain ⟨hz,hz'⟩ := S.load i p hp (by linarith only [h₆,thick_pos m])
  have he : S.out i p = T.A.place y := by
    rw [out,matched_unique T.A hz hy hz' hd]
    apply G.low_out
    unfold thickness
    linarith only [h₂,h₅,hr,Nat.cast_nonneg (α:=ℝ) m]
  exact he ▸ S.available hb hp h₆

theorem stable (hp : p ∉ T.core hb i)
    (hl : Lattice B.b p) (hg : gap ν m (T.c i) p ≤ pitch m-4*thickness m) :
    ∃ w : Pt, ∀ q, Lattice B.b q → d2 q p ≤ (2*m:ℝ)*(2*m) →
      d2 (S.out i q) (plusP q w) ≤ accuracy m := by
  have ht : 24*m+1 ≤ thickness m := by unfold thickness; linarith [Nat.cast_nonneg (α:=ℝ) m]
  by_cases hh : G.a+thickness m/4 ≤ radius ν p
  · have hh' : G.a+3*thickness m/4 < radius ν p :=
      lt_of_not_ge (fun e => hp ((T.core_iff hb).mpr ⟨hl,hg,hh,e⟩))
    refine ⟨origin,?_⟩
    intro q _ hd
    have hq := (upper_lower G.unit (by positivity) hd).2
    rw [out,G.high_out (by linarith only [ht,hq,hh'])]
    rw [plusDist]
    simpa [norm2,dot,origin,accuracy] using sq_nonneg (thickness m^2)
  refine ⟨v i,?_⟩
  intro q hq hd
  have hh' := radius_step G.unit (by positivity) hd
  have hk := gap_step G.unit (by positivity) hd m (T.c i)
  rw [out,G.low_out (by linarith only [ht,hh',hh])]
  exact (S.load i q hq (by linarith only [ht,hg,hk,Nat.cast_nonneg (α:=ℝ) m])).2

theorem regular (hp : Lattice B.b p) (hg : gap ν m (T.c i) p ≤ pitch m-4*thickness m)
    (hn : S.out i p ∉ (S.pieces hb).central) : (S.fill hb).Flat (S.out i p) := by
  obtain ⟨w,h⟩ := S.stable hb (fun h => hn ((S.pieces hb).member h)) hp hg
  intro z hz
  have h₁ := latticePlus hp (boxLattice _ _ _ hz)
  have h₂ := box_step hb hz p
  have h₃ := gap_step G.unit (by positivity) h₂ m (T.c i)
  exact ⟨_,S.available hb h₁ (by
    linarith only [hg,h₃,thick_lower m,Nat.cast_nonneg (α:=ℝ) m]),
    local_pair (h p hp (by simp [d2,csub,norm2,dot]; positivity)) (h _ h₁ h₂)⟩

end Stock
end


section
open Classical
variable {B : Bulk ℝ} {Y : Layer} {A : Frame} {ν x y c p q z τ : Pt}
variable {R : ℝ} {m k : ℕ} {G : Gauge ν R m} {E : Set Pt} {i : Fin k}

def Layout.all (T : Layout B Y E G k) (n : ℤ) :=
  (∀ i, T.c i ∈ active R m n) ∧ ∀ c ∈ active R m n,
    (∃ τ, Solid B Y T.A ν m c τ) → ∃ i, T.c i = c

theorem layout (B : Bulk ℝ) (n : ℤ) (h : ∀ x ∈ Y.X,
    Y.point x ∈ E ↔ inSquare ν (2*G.a) (A.place x)) :
    ∃ k, ∃ T : Layout B Y E G k, T.A = A ∧ T.all n := by
  let S := (active R m n).filter fun c => ∃ τ, Solid B Y A ν m c τ
  let f := S.equivFin.symm
  let c : Fin S.card → Pt := fun i => f i
  have hc (i) : c i ∈ S := (f i).2
  have ha (i) := (Finset.mem_filter.mp (hc i)).1
  choose t ht using fun i => (Finset.mem_filter.mp (hc i)).2
  refine ⟨S.card,⟨A,h,c,t,?_,ht⟩,rfl,ha,?_⟩
  · intro i j hij
    exact active_apart (ha i) (ha j) (fun e => hij (f.injective (Subtype.ext e)))
  intro p hp hs
  have hm : p ∈ S := Finset.mem_filter.mpr ⟨hp,hs⟩
  refine ⟨f.symm ⟨p,hm⟩,?_⟩
  change ((f (f.symm ⟨p,hm⟩)).val : Pt) = p
  rw [f.apply_symm_apply]

namespace Stock
variable {T : Layout B Y E G k} {v : Fin k → Pt} (S : Stock T v) (hb : B.correct) {n : ℤ}

theorem strip_index (ht : T.all n) (hc : c ∈ active R m n)
    (hg : gap ν m c x ≤ pitch m-8*thickness m) (hx : x ∈ (S.pieces hb).strip) :
    ∃ i, T.c i = c ∧ ∃ p ∈ S.list hb i, S.out i p = x := by
  obtain ⟨j,p,hp,he⟩ := (S.pieces hb).mem_strip.mp hx
  change S.out j p = x at he
  refine ⟨j,?_,p,hp,he⟩
  by_contra hn
  have ha := gap_apart (active_apart (ht.1 j) hc hn) ν m x
  have hh := ((S.listed hb).mp hp).2.2.1
  rw [he] at hh
  linarith only [ha,hg,hh,thick_pos m]

theorem inhabited (ht : T.all n) (hc : c ∈ active R m n)
    (hg : gap ν m c x ≤ pitch m-8*thickness m) (hx : (S.fill hb).Has x) :
    ¬Vacuum Y T.A ν m c := by
  intro he
  have hg' : gap ν m c x ≤ 2*pitch m := by linarith only [hg,thick_pos m,pitch_pos m]
  rcases hx with hk|hs|hr
  · obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hk
    exact (he.empty y (List.mem_toFinset.mp (Finset.mem_filter.mp hy).1)).not_ge hg'
  · obtain ⟨j,rfl,_⟩ := S.strip_index hb ht hc hg hs
    exact ((T.solid j).inside x hg').not_ge (he.outside x hg')
  exact hr.2.2.not_ge (he.outside x hg')

theorem site_of_fresh (ht : T.all n) (hg : gap ν m (T.c i) x ≤ pitch m-8*thickness m)
    (hx : (S.fill hb).Has x) (hk : x ∉ (S.fill hb).kept) :
    ∃ p, Lattice B.b p ∧ gap ν m (T.c i) p ≤ pitch m-4*thickness m ∧ S.out i p = x := by
  rcases hx.resolve_left hk with hs|hr
  · obtain ⟨j,hj,p,hp,rfl⟩ := S.strip_index hb ht (ht.1 i) hg hs
    have hij : j = i := by
      by_contra hn
      have h := T.apart _ _ hn
      rw [hj,dist_self] at h
      norm_num at h
    subst j
    obtain ⟨hl,h₁,_⟩ := (S.listed hb).mp hp
    have hd := S.move hl h₁
    rw [distSymm] at hd
    have hh := gap_step G.unit (by norm_num) hd m (T.c i)
    exact ⟨p,hl,by linarith only [hg,hh,thick_lower m,Nat.cast_nonneg (α:=ℝ) m],rfl⟩
  refine ⟨x,referenceLattice hr.2,by linarith only [hg,thick_pos m],?_⟩
  exact G.high_out (by linarith only [hr.1,thick_pos m]) _

/-- Away from a seam every shallow failure is in a broken tile. -/
theorem broken_of_failed (ht : T.all n) (hc : c ∈ active R m n)
    (hg : gap ν m c x ≤ pitch m-8*thickness m)
    (hf : (S.pieces hb).failed hb (fun i => (S.hv i).2) x) :
    broken B Y T.A ν m c := by
  have hx : (S.fill hb).Has x := by
    rcases hf.2 with ⟨y,hy,rfl,_⟩|h
    · exact Or.inl (Finset.mem_image.mpr ⟨y,hy,rfl⟩)
    exact h.1
  refine ⟨S.inhabited hb ht hc hg hx,?_⟩
  intro hs
  obtain ⟨i,rfl⟩ := ht.2 c hc hs
  rcases hf.2 with ⟨y,hy,rfl,hn⟩|⟨hx,hk,hn,hf⟩
  · exact hn (S.unchanged hb hy hg)
  obtain ⟨p,hp,hg',rfl⟩ := S.site_of_fresh hb ht hg hx hk
  exact hf (S.regular hb hp hg' hn)

end Stock
end

end PlanarLJ.Cap.Rim
