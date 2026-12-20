import CapRimShell

noncomputable section
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
namespace PlanarLJ.Cap.Rim

section
open Classical

variable {R : ℝ} {m : ℕ} {ν x y : Pt} {G : Gauge ν R m}
variable {B : Bulk ℝ} {Y : Layer} {E : Set Pt}

/-- Only the intervening strip is supplied. Its two end plateaus must
come from the actual configurations on the two sides of the cut. -/
structure Fill (B : Bulk ℝ) (Y : Layer) (E : Set Pt) (G : Gauge ν R m) where
  A : Frame
  exact : ∀ x ∈ Y.X, Y.point x ∈ E ↔ inSquare ν (2*G.a) (A.place x)
  strip : Finset Pt
  out : ∀ x ∈ strip, ¬ inSquare ν (2*G.a) x
  top : ∀ x ∈ strip, radius ν x < G.a + thickness m
  sep : ∀ x ∈ strip, ∀ y ∈ strip, x ≠ y → 855^2 ≤ (1000:ℝ)^2*d2 x y
  lower : ∀ x ∈ strip, radius ν x ≤ G.a+1 → ∃ y ∈ Y.X, A.place y = x
  upper : ∀ x ∈ strip, G.a+thickness m-1 ≤ radius ν x → Lattice B.b x

namespace Fill

variable (F : Fill B Y E G)

def kept := (old Y E).image F.A.place

def Has (x : Pt) := x ∈ F.kept ∨ x ∈ F.strip ∨
    G.a+thickness m ≤ radius ν x ∧ referenceSite B ν x

theorem in_cut (hx : x ∈ F.kept) : inSquare ν (2*G.a) x := by
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨hz,h⟩ := Finset.mem_filter.mp hz
  exact (F.exact _ (List.mem_toFinset.mp hz)).mp h

theorem retain (hy : y ∈ Y.X) (hx : inSquare ν (2*G.a) (F.A.place y)) :
    F.A.place y ∈ F.kept :=
  Finset.mem_image.mpr ⟨y,Finset.mem_filter.mpr
    ⟨List.mem_toFinset.mpr hy,(F.exact _ hy).mpr hx⟩,rfl⟩

theorem old_radius (hx : x ∈ F.kept) : radius ν x ≤ G.a := by
  linarith only [radius_in (F.in_cut hx)]

theorem source (hx : F.Has x) (hr : radius ν x ≤ G.a+1) :
    ∃ y ∈ Y.X, F.A.place y = x := by
  rcases hx with h|h|h
  · obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
    exact ⟨y,List.mem_toFinset.mp (Finset.mem_filter.mp hy).1,rfl⟩
  · exact F.lower _ h hr
  · linarith only [hr,h.1,thick_lower m,Nat.cast_nonneg (α:=ℝ) m]

theorem frozen (hx : F.Has x) (hr : G.a+thickness m-1 ≤ radius ν x) : Lattice B.b x := by
  rcases hx with h|h|h
  · linarith only [hr,F.old_radius h,thick_lower m,Nat.cast_nonneg (α:=ℝ) m]
  · exact F.upper _ h hr
  · exact referenceLattice h.2

theorem exterior (hx : F.Has x) (hr : G.a+thickness m ≤ radius ν x) :
    referenceSite B ν x := by
  rcases hx with h|h|h
  · linarith only [hr,F.old_radius h,thick_lower m,Nat.cast_nonneg (α:=ℝ) m]
  · exact False.elim ((F.top _ h).not_ge hr)
  · exact h.2

theorem between (hx : F.Has x) (hl : G.a < radius ν x) (hr : radius ν x < G.a+thickness m) :
    x ∈ F.strip := by
  rcases hx with h|h|h
  · exact False.elim (hl.not_ge (F.old_radius h))
  · exact h
  · exact False.elim (hr.not_ge h.1)

theorem separation (hb : B.correct) (hs : Loose Y.X) (hx : F.Has x) (hy : F.Has y)
    (hn : x ≠ y) : 855^2 ≤ (1000:ℝ)^2*d2 x y := by
  by_cases h : 1 ≤ d2 x y
  · linarith
  have hd : d2 x y ≤ 1*1 := by linarith
  have h₁ := radius_step G.unit (by norm_num : (0:ℝ) ≤ 1) hd
  have h₂ := radius_step G.unit (by norm_num : (0:ℝ) ≤ 1) (x:=y) (y:=x) (by rwa [distSymm])
  by_cases h₀ : radius ν x ≤ G.a ∨ radius ν y ≤ G.a
  · obtain ⟨a,ha,rfl⟩ := F.source hx (by rcases h₀ with h|h <;> linarith)
    obtain ⟨b,hb,rfl⟩ := F.source hy (by rcases h₀ with h|h <;> linarith)
    rw [F.A.iso]
    exact hs a ha b hb (fun e => hn (congrArg _ e))
  by_cases ht : G.a+thickness m ≤ radius ν x ∨ G.a+thickness m ≤ radius ν y
  · have ha := F.frozen hx (by rcases ht with h|h <;> linarith)
    have hb' := F.frozen hy (by rcases ht with h|h <;> linarith)
    exact False.elim (h (latticeSep hb.2.1 ha hb' hn))
  push_neg at h₀ ht
  exact F.sep x (F.between hx h₀.1 ht.1) y (F.between hy h₀.2 ht.2) hn

theorem make (hb : B.correct) (hs : Loose Y.X) :
    ∃ C : Cell B ν, C.l = G.side ∧ ∀ x, C.member x ↔ F.Has x := by
  obtain ⟨Z,_,hf⟩ := frozenCell realField hb G.unit G.side_pos
  let X := (F.kept ∪ F.strip ∪ Z.toFinset.filter
    (fun x => G.a+thickness m ≤ radius ν x)).toList
  have hclear : G.a+thickness m < G.side/2 := by
    have h₀ := G.wide
    unfold Gauge.side
    linarith only [h₀,G.large]
  have he (x) : x ∈ X ↔ inSquare ν G.side x ∧ F.Has x := by
    unfold X
    rw [Finset.mem_toList,Finset.mem_union,Finset.mem_union,Finset.mem_filter,List.mem_toFinset,hf]
    constructor
    · rintro ((h|h)|⟨⟨hi,h⟩,hr⟩)
      · refine ⟨inside_of_radius ?_,Or.inl h⟩
        linarith only [F.old_radius h,hclear,thick_lower m,Nat.cast_nonneg (α:=ℝ) m]
      · exact ⟨inside_of_radius ((F.top x h).trans hclear),Or.inr (Or.inl h)⟩
      · exact ⟨hi,Or.inr (Or.inr ⟨hr,h⟩)⟩
    · rintro ⟨hi,h|h|⟨hr,h⟩⟩
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr ⟨⟨hi,h⟩,hr⟩
  have hw (x) : x ∈ X ∨ referenceSite B ν x ∧ ¬inSquare ν G.side x ↔ F.Has x := by
    rw [he]
    by_cases hi : inSquare ν G.side x
    · simp [hi]
    have hr : G.a + thickness m ≤ radius ν x :=
      hclear.le.trans (le_of_not_gt (mt inside_of_radius hi))
    simp only [hi,not_false_eq_true,and_true,false_and,false_or]
    exact ⟨fun h => Or.inr (Or.inr ⟨hr,h⟩),fun h => F.exterior h hr⟩
  refine ⟨⟨G.side,X,G.side_pos,?_⟩,rfl,hw⟩
  refine ⟨Finset.nodup_toList _,fun x hx => ((he _).mp hx).1,?_,?_⟩
  · intro x hi hc
    have hr : G.a+thickness m ≤ radius ν x := by
      by_contra! hh
      obtain ⟨hl,ht⟩ := radius_abs ν x
      apply hc
      simp only [interiorBox,abs_modR]
      have hm := G.collar
      unfold Gauge.side at hm ⊢
      constructor <;> linarith
    rw [he,and_iff_right hi]
    exact ⟨fun h => F.exterior h hr,fun h => Or.inr (Or.inr ⟨hr,h⟩)⟩
  · exact fun x y hx hy => F.separation hb hs ((hw x).mp hx) ((hw y).mp hy)

end Fill

end

section
def accuracy (m : ℕ) := (1/(thickness m)^2)^2

def Slow (m : ℕ) (u : Pt → ℝ) :=
  ∀ p q, (u p-u q)^2 * (thickness m)^2 ≤ 9*d2 p q

def flow (u : Pt → ℝ) (v p : Pt) := plusP p (scale (u p) v)

def blend (u : Pt → ℝ) (p y : Pt) := plusP p (scale (u p) (csub y p))

variable {B : Bulk ℝ} {m : ℕ} {u : Pt → ℝ} {p q x y a v τ : Pt}

theorem blend_close (hu : u p ∈ Set.Icc (0:ℝ) 1)
    (h : d2 y (plusP p v) ≤ accuracy m) :
    d2 (blend u p y) (flow u v p) ≤ accuracy m := by
  rw [show d2 (blend u p y) (flow u v p) = (u p)^2*d2 y (plusP p v) by
    simp only [d2,blend,flow,dot,norm2,csub,plusP,scale]; ring]
  exact (mul_le_of_le_one_left (norm_pos _) (by nlinarith [hu.1,hu.2])).trans h

theorem small_error (m : ℕ) : 4*accuracy m ≤ (tol m^2)^2 := by
  unfold accuracy thickness tol
  field_simp
  norm_num

theorem tol_sq (m : ℕ) : (tol m^2)^2 ≤ tol m^2/4 := by
  have h : tol m^2 ≤ 1/4 := by nlinarith [tol_small m,tol_pos m]
  nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg (tol m))]

theorem slow_shift (hu : Slow m u) (hv : norm2 v ≤ 4) (p q : Pt) :
    (u q-u p)^2 * norm2 v ≤ tol m^2/4 * d2 p q := by
  have ht := hu q p
  rw [distSymm q p] at ht
  apply (mul_le_mul_of_nonneg_left hv (sq_nonneg _)).trans
  unfold thickness at ht
  unfold tol
  field_simp
  linarith only [ht,sq_nonneg ((u q-u p)*((m:ℝ)+1))]

theorem close_flow (hu : Slow m u) (hv : norm2 v ≤ 4) (ha : 1 ≤ d2 p q)
    (hx : d2 x (flow u v p) ≤ accuracy m) (hy : d2 y (flow u v q) ≤ accuracy m) :
    CloseBond x y (csub q p) v (u q-u p) (tol m) := by
  have he : norm2 (csub q p) = d2 p q := distSymm q p
  have hd : d2 (csub y x) (plusP (csub q p) (scale (u q-u p) v)) =
      d2 (csub y (flow u v q)) (csub x (flow u v p)) := by
    simp only [d2,flow,dot,norm2,csub,plusP,scale]
    ring
  have hs := Window.triangleSq (csub y (flow u v q)) origin (csub x (flow u v p))
  rw [distZero,distSymm origin,distZero] at hs
  change _ ≤ 2*d2 y (flow u v q) + 2*d2 x (flow u v p) at hs
  have h₂ : d2 (csub y x) (plusP (csub q p) (scale (u q-u p) v)) ≤
      (tol m^2)^2*d2 p q := by
    rw [hd]
    apply le_trans _ (le_mul_of_one_le_right (sq_nonneg _) ha)
    linarith only [hs,hx,hy,small_error m]
  unfold CloseBond
  rw [he]
  refine ⟨?_,h₂⟩
  have ht := Window.triangleSq (csub y x) (plusP (csub q p) (scale (u q-u p) v)) (csub q p)
  rw [distSymm (plusP _ _),plusDist,show norm2 (scale (u q-u p) v) =
    (u q-u p)^2*norm2 v by simp only [norm2,dot,scale]; ring] at ht
  linarith only [ht,h₂,slow_shift hu hv p q,mul_le_mul_of_nonneg_right (tol_sq m) (by linarith : 0 ≤ d2 p q)]

theorem flow_separated (hu : Slow m u) (hv : norm2 v ≤ 4) (ha : 1 ≤ d2 p q)
    (hx : d2 x (flow u v p) ≤ accuracy m) (hy : d2 y (flow u v q) ≤ accuracy m) :
    855^2 ≤ (1000:ℝ)^2*d2 x y := by
  have hp : 0 < norm2 (csub q p) := (by linarith : 0 < d2 p q).trans_eq (distSymm p q)
  have hh := (abs_le.mp (close_ratio hp (tol_pos m) (tol_small m)
    (close_flow hu hv ha hx hy)).1).1
  have ht : -(1/8) ≤ (d2 x y - norm2 (csub q p))/norm2 (csub q p) :=
    le_trans (by linarith only [tol_small m]) hh
  rw [le_div_iff₀ hp,show norm2 (csub q p) = d2 p q from distSymm q p] at ht
  linarith only [ht,ha]

end

section
variable {B : Bulk ℝ} {R : ℝ} {m : ℕ} {ν x y : Pt} {G : Gauge ν R m}
variable {Y : Layer} {E : Set Pt} {C : Cell B ν} {bad : Finset Pt}

namespace Fill

variable (F : Fill B Y E G)

/-- The unmatched side of the inner cut only needs forward supply.
The lower plateau rules out every extra repulsive interaction. -/
def Unchanged (x : Pt) :=
  ∀ y ∈ Y.X, d2 x y ≤ (m:ℝ)*m → F.Has (F.A.place y)

/-- The fresh plateau also needs only a forward test at the observed
site. The tolerance allows each endpoint its own matching error. -/
def Flat (x : Pt) :=
  ∀ a ∈ latticeBox B.b m, ∃ y, F.Has y ∧ d2 (csub y x) a ≤ 4*accuracy m

theorem strip_shallow (hx : x ∈ F.strip) : G.shallow x :=
  ⟨fun h => F.out _ hx (G.deep_inside h),fun h => (F.top _ hx).not_ge (G.far_out h)⟩

theorem old_source (hx : x ∈ F.kept) (hy : F.Has y) (hd : d2 x y < 1) :
    ∃ z ∈ Y.X, F.A.place z = y := by
  have h : d2 y x ≤ 1*1 := by rw [distSymm]; linarith
  exact F.source hy (by linarith only [F.old_radius hx,radius_step G.unit (by norm_num) h])

theorem inner_test (hw : ∀ x, C.member x ↔ F.Has x) (hx : F.A.place x ∈ F.kept)
    (hs : G.shallow (F.A.place x) → F.A.place x ∉ bad → F.Unchanged x) :
    Retained C F.A Y x (G.depth bad (F.A.place x)) := by
  intro hm
  refine ⟨?_,fun _ hy hd => F.old_source hx ((hw _).mp hy) hd⟩
  intro y hy hd
  apply (hw _).mpr
  by_cases h : G.deep (F.A.place x)
  · rw [Gauge.depth,if_pos h,← F.A.iso] at hd
    have he := (G.deep_level h).2.1
    rw [distSymm] at hd
    have hh' := radius_step G.unit (by positivity) hd
    have hj : (m:ℝ) ≤ G.before (F.A.place x) := by exact_mod_cast (G.deep_level h).1
    exact Or.inl (F.retain hy (inside_of_radius (by
      linarith only [he,hh',hj,show (0:ℝ) < m by exact_mod_cast G.cut])))
  have ho := G.small_of_inside (F.in_cut hx)
  rw [Gauge.depth,if_neg h,if_neg ho] at hm hd
  split at hm
  · exact False.elim ((lt_irrefl _) hm)
  · rename_i hb
    rw [if_neg hb] at hd
    exact hs ⟨h,ho⟩ hb y hy hd

theorem flat_test (hb : B.correct) (hw : ∀ x, C.member x ↔ F.Has x)
    (hx : F.Has x) (h : F.Flat x) : Regular C x m := by
  intro _ a ha
  by_cases he : a = origin
  · subst a
    exact ⟨x,(hw _).mpr hx,by simp [CloseBond,d2,csub,norm2,dot,scale,origin,plusP]⟩
  obtain ⟨y,hy,hd⟩ := h _ ha
  have ha' : 1 ≤ norm2 a := by
    rw [← distZero]
    exact latticeSep hb.2.1 (boxLattice _ _ _ ha) (latticeOrigin _) he
  have he := hd.trans (small_error m)
  refine ⟨y,(hw _).mpr hy,he.trans ?_,?_⟩
  · exact le_trans (by nlinarith only [tol_sq m,sq_nonneg (tol m)])
      (le_mul_of_one_le_right (sq_nonneg _) ha')
  · rw [show plusP a (scale 0 origin) = a by ext <;> simp [plusP,scale]]
    exact he.trans (le_mul_of_one_le_right (sq_nonneg _) ha')

theorem far_test (hb : B.correct) (hw : ∀ x, C.member x ↔ F.Has x)
    (hx : F.Has x) (h : G.far x) :
    Regular C x (min (G.radial x) (Gauge.phase ν x)) := by
  let j := min (G.radial x) (Gauge.phase ν x)
  intro hj a ha
  have hr := F.exterior hx (G.far_out h)
  have hp : (j:ℝ) ≤ (-dot x ν - 1)/2 :=
    (Nat.le_floor_iff' (show j ≠ 0 from hj.ne')).mp (min_le_right _ _)
  have hd : d2 x (plusP x a) ≤ (2*(j:ℝ))*(2*j) := by
    rw [plusDist]; simpa only [natR_real] using boxRadius hb.2.1 ha
  have hu := (projections (frame G.unit) (by positivity) hd).1
  have hf := radius_step G.unit (by positivity) hd
  have hh : (j:ℝ) ≤ G.radial x := by exact_mod_cast (min_le_left (G.radial x) (Gauge.phase ν x))
  refine ⟨plusP x a,(hw _).mpr (Or.inr (Or.inr ⟨?_,⟨?_,?_⟩⟩)),?_⟩
  · linarith only [(G.far_level h).2.1,hf,hh]
  · exact latticeToBox (latticePlus (referenceLattice hr) (boxLattice _ _ _ ha))
  · linarith only [hu.1,hp]
  · have he : csub (plusP x a) x = a := by ext <;> simp [csub,plusP]
    have ha' := norm_pos a
    rw [CloseBond,he,show plusP a (scale 0 origin) = a by ext <;> simp [plusP,scale],
      show d2 a a = 0 by simp [d2,csub,norm2,dot]]
    constructor <;> positivity

theorem new_test (hb : B.correct) (hw : ∀ x, C.member x ↔ F.Has x)
    (hx : F.Has x) (ho : x ∉ F.kept) (hs : G.shallow x → x ∉ bad → F.Flat x) :
    Regular C x (G.depth bad x) := by
  have hd : ¬G.deep x := by
    intro hd
    rcases hx with h|h|h
    · exact ho h
    · exact F.out _ h (G.deep_inside hd)
    · linarith only [h.1,radius_in (G.deep_inside hd),thick_lower m,Nat.cast_nonneg (α:=ℝ) m]
  rw [Gauge.depth,if_neg hd]
  split
  · rename_i hh
    exact F.far_test hb hw hx hh
  · rename_i hh
    split
    · exact fun h => False.elim ((lt_irrefl _) h)
    · rename_i he
      exact F.flat_test hb hw hx (hs ⟨hd,hh⟩ he)

end Fill

end

end PlanarLJ.Cap.Rim
