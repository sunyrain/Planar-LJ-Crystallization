import CapRimGrid
noncomputable section
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
namespace PlanarLJ.Cap.Rim

section
open Classical
variable {B : Bulk ℝ} {Y : Layer} {A : Frame} {ν x y c p q z v τ : Pt}
variable {R : ℝ} {m k : ℕ} {G : Gauge ν R m} {E : Set Pt} {i : Fin k}

/-- A single match on a doubled square suffices for every relabelling
used later to control the first variation. -/
structure Solid (B : Bulk ℝ) (Y : Layer) (A : Frame) (ν : Pt) (m : ℕ) (c τ : Pt) : Prop where
  inside : ∀ x, gap ν m c x ≤ 2*pitch m → dot x ν < 0
  supply : ∀ q, gap ν m c q ≤ 2*pitch m → Lattice B.b (csub q τ) →
    ∃ y ∈ Y.X, d2 (A.place y) q ≤ accuracy m
  exhaust : ∀ y ∈ Y.X, gap ν m c (A.place y) ≤ 2*pitch m →
    ∃ q, Lattice B.b (csub q τ) ∧ d2 (A.place y) q ≤ accuracy m

structure Vacuum (Y : Layer) (A : Frame) (ν : Pt) (m : ℕ) (c : Pt) : Prop where
  outside : ∀ x, gap ν m c x ≤ 2*pitch m → 0 ≤ dot x ν
  empty : ∀ y ∈ Y.X, 2*pitch m < gap ν m c (A.place y)

def broken (B : Bulk ℝ) (Y : Layer) (A : Frame) (ν : Pt) (m : ℕ) (c : Pt) :=
  ¬Vacuum Y A ν m c ∧ ¬∃ τ, Solid B Y A ν m c τ

theorem Solid.forward (hs : Solid B Y A ν m c τ) (hu : unit ν)
    (hv : Represents B.b τ v) (hp : Lattice B.b p) (hg : gap ν m c p ≤ pitch m+8) :
    ∃ y ∈ Y.X, d2 (A.place y) (plusP p v) ≤ accuracy m := by
  apply hs.supply
  · have hd : d2 (plusP p v) p ≤ 2*2 := by rw [distSymm,plusDist]; linarith only [hv.2]
    have hh := gap_step hu (by norm_num) hd m c
    linarith only [hg,hh,pitch_wide m,thick_lower m,Nat.cast_nonneg (α:=ℝ) m]
  rw [show csub (plusP p v) τ = csub p (csub τ v) by ext <;> simp [plusP,csub] <;> ring]
  exact latticeDiff hp hv.1

theorem Solid.backward (hs : Solid B Y A ν m c τ) (hv : Represents B.b τ v)
    (hy : y ∈ Y.X) (hg : gap ν m c (A.place y) ≤ 2*pitch m) :
    ∃ p, Lattice B.b p ∧ d2 (A.place y) (plusP p v) ≤ accuracy m := by
  obtain ⟨q,hq,hd⟩ := hs.exhaust _ hy hg
  refine ⟨_,latticePlus hq hv.1,?_⟩
  rwa [show plusP (plusP (csub q τ) (csub τ v)) v = q by ext <;> simp [plusP,csub]]

theorem box_step (hb : B.correct) (hz : z ∈ latticeBox B.b m) (p : Pt) :
    d2 (plusP p z) p ≤ (2*m:ℝ)*(2*m) := by
  rw [distSymm,plusDist]
  simpa only [natR_real] using boxRadius hb.2.1 hz

theorem upper_lower (hu : unit ν) {a : ℝ} (ha : 0 ≤ a) (hd : d2 x y ≤ a*a) :
    radius ν x ≤ radius ν y+a ∧ radius ν y ≤ radius ν x+a :=
  ⟨radius_step hu ha hd,radius_step hu ha (by rwa [distSymm])⟩

theorem distance_three (hv : norm2 v ≤ 4) (h : d2 y (plusP p v) ≤ accuracy m) :
    d2 y p ≤ 3*3 := by
  have hd := Window.triangleSq y (plusP p v) p
  rw [distSymm (plusP p v),plusDist] at hd
  linarith only [h,hd,hv,small_accuracy m]

theorem matched_unique (A : Frame) (hx : x ∈ Y.X) (hy : y ∈ Y.X)
    (h : d2 (A.place x) q ≤ accuracy m) (k : d2 (A.place y) q ≤ accuracy m) : x = y := by
  by_contra hn
  have hd := Window.triangleSq (A.place x) q (A.place y)
  rw [A.iso,distSymm q] at hd
  have ht : tol m ^ 2 ≤ 1/4 := by nlinarith only [tol_small m,tol_pos m]
  linarith only [hd,Y.sep.2 _ hx _ hy hn,h,k,small_error m,tol_sq m,ht]

structure Layout (B : Bulk ℝ) (Y : Layer) (E : Set Pt) (G : Gauge ν R m) (k : ℕ) where
  A : Frame
  cut : ∀ x ∈ Y.X, Y.point x ∈ E ↔ inSquare ν (2*G.a) (A.place x)
  c : Fin k → Pt
  τ : Fin k → Pt
  apart : ∀ i j, i ≠ j → 2 ≤ dist (c i) (c j)
  solid : ∀ i, Solid B Y A ν m (c i) (τ i)

namespace Layout
variable (T : Layout B Y E G k) (hb : B.correct)

def select (hb : B.correct) (i : Fin k) (f : Pt → Prop) :=
  (lattice_finite hb G.unit m (T.c i)).toFinset.filter fun p =>
    gap ν m (T.c i) p ≤ pitch m+8 ∧ f p

theorem mem_select {f : Pt → Prop} :
    p ∈ T.select hb i f ↔ Lattice B.b p ∧ gap ν m (T.c i) p ≤ pitch m+8 ∧ f p := by
  rw [select,Finset.mem_filter,Set.Finite.mem_toFinset]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h =>
    ⟨⟨h.1,by linarith only [h.2.1,pitch_wide m,thick_lower m,Nat.cast_nonneg (α:=ℝ) m]⟩,h.2⟩⟩

def core (hb : B.correct) (i : Fin k) := T.select hb i fun p =>
  gap ν m (T.c i) p ≤ pitch m-4*thickness m ∧
  G.a+thickness m/4 ≤ radius ν p ∧ radius ν p ≤ G.a+3*thickness m/4

theorem core_iff : p ∈ T.core hb i ↔ Lattice B.b p ∧
    gap ν m (T.c i) p ≤ pitch m-4*thickness m ∧
    G.a+thickness m/4 ≤ radius ν p ∧ radius ν p ≤ G.a+3*thickness m/4 := by
  rw [core,mem_select]
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,by linarith only [h.2.1,thick_pos m],h.2⟩⟩

end Layout

structure Stock (T : Layout B Y E G k) (v : Fin k → Pt) where
  hv : ∀ i, Represents B.b (T.τ i) (v i)
  start : Fin k → Pt → Pt
  load : ∀ i p, Lattice B.b p → gap ν m (T.c i) p ≤ pitch m+8 →
    start i p ∈ Y.X ∧ d2 (T.A.place (start i p)) (plusP p (v i)) ≤ accuracy m

theorem Layout.stock (T : Layout B Y E G k) {v : Fin k → Pt}
    (hv : ∀ i, Represents B.b (T.τ i) (v i)) : Nonempty (Stock T v) := by
  have h (i : Fin k) (p : Pt) : ∃ y, Lattice B.b p → gap ν m (T.c i) p ≤ pitch m+8 →
      y ∈ Y.X ∧ d2 (T.A.place y) (plusP p (v i)) ≤ accuracy m := by
    by_cases ht : Lattice B.b p ∧ gap ν m (T.c i) p ≤ pitch m+8
    · obtain ⟨y,hy⟩ := (T.solid i).forward G.unit (hv i) ht.1 ht.2
      exact ⟨y,fun _ _ => hy⟩
    exact ⟨p,fun hp hg => False.elim (ht ⟨hp,hg⟩)⟩
  choose f hf using h
  exact ⟨hv,f,hf⟩

end


section
open Classical
namespace Stock
variable {B : Bulk ℝ} {Y : Layer} {A : Frame} {ν x y c p q z τ : Pt}
variable {R : ℝ} {m k : ℕ} {G : Gauge ν R m} {E : Set Pt} {i : Fin k}
variable {T : Layout B Y E G k} {v : Fin k → Pt} (S : Stock T v) (hb : B.correct)

def out (i : Fin k) (p : Pt) := blend G.ramp p (T.A.place (S.start i p))

def list (hb : B.correct) (i : Fin k) := T.select hb i fun p =>
  gap ν m (T.c i) (S.out i p) ≤ pitch m-4 ∧
  ¬inSquare ν (2*G.a) (S.out i p) ∧ radius ν (S.out i p) < G.a+thickness m

theorem listed : p ∈ S.list hb i ↔ Lattice B.b p ∧ gap ν m (T.c i) p ≤ pitch m+8 ∧
    gap ν m (T.c i) (S.out i p) ≤ pitch m-4 ∧
    ¬inSquare ν (2*G.a) (S.out i p) ∧ radius ν (S.out i p) < G.a+thickness m :=
  T.mem_select hb

theorem move (hp : Lattice B.b p) (hg : gap ν m (T.c i) p ≤ pitch m+8) :
    d2 (S.out i p) p ≤ 3*3 :=
  G.ramp_move (S.hv i).2 (S.load i p hp hg).2

theorem interior (hp : Lattice B.b p) (hg : gap ν m (T.c i) p ≤ pitch m-thickness m)
    (hl : G.a+3 < radius ν p) (hh : radius ν p < G.a+thickness m-3) : p ∈ S.list hb i := by
  have hg' : gap ν m (T.c i) p ≤ pitch m+8 := by linarith only [hg,thick_pos m]
  have hd := S.move hp hg'
  obtain ⟨ha,hb'⟩ := upper_lower G.unit (by norm_num) hd
  have hs := gap_step G.unit (by norm_num) hd m (T.c i)
  exact (S.listed hb).mpr ⟨hp,hg',by
    linarith only [hg,hs,thick_lower m,Nat.cast_nonneg (α:=ℝ) m],
    fun h => by linarith only [hl,hb',radius_in h],by linarith only [hh,ha]⟩

theorem block (hp : p ∈ T.core hb i) (hq : Lattice B.b q)
    (hd : d2 q p ≤ (2*m:ℝ)*(2*m)) : q ∈ S.list hb i := by
  obtain ⟨_,hg,hl,hh⟩ := (T.core_iff hb).mp hp
  obtain ⟨ha,hb'⟩ := upper_lower G.unit (by positivity) hd
  have hs := gap_step G.unit (by positivity) hd m (T.c i)
  have ht : 8*m+16 ≤ thickness m := by unfold thickness; linarith [Nat.cast_nonneg (α:=ℝ) m]
  apply S.interior hb hq
  · linarith only [hg,hs,thick_lower m,Nat.cast_nonneg (α:=ℝ) m]
  all_goals linarith only [ha,hb',hl,hh,ht,Nat.cast_nonneg (α:=ℝ) m]

theorem separated {j : Fin k} (hne : i ≠ j) (hp : p ∈ S.list hb i)
    (hq : q ∈ S.list hb j) : 1 ≤ d2 (S.out i p) (S.out j q) := by
  by_contra! hd
  have hh := gap_step G.unit (by norm_num : (0:ℝ) ≤ 1)
    (show d2 (S.out i p) (S.out j q) ≤ 1*1 by linarith only [hd]) m (T.c j)
  have he := gap_apart (T.apart i j hne) ν m (S.out i p)
  linarith only [he,hh,((S.listed hb).mp hp).2.2.1,((S.listed hb).mp hq).2.2.1]

def pieces (hb : B.correct) : Pieces B Y E G (T.core hb) v where
  A := T.A
  cut := T.cut
  list := S.list hb
  start := S.start
  grid := fun _ _ h => ((S.listed hb).mp h).1
  source := fun i p h => (S.load i p ((S.listed hb).mp h).1 ((S.listed hb).mp h).2.1).1
  matchAt := fun i p h => (S.load i p ((S.listed hb).mp h).1 ((S.listed hb).mp h).2.1).2
  inner := fun _ _ h => ((S.listed hb).mp h).2.2.2.1
  outer := fun _ _ h => ((S.listed hb).mp h).2.2.2.2
  gap := fun _ _ h _ hp _ hq => S.separated hb h hp hq
  middle := by
    intro i p hp
    apply S.block hb hp ((T.core_iff hb).mp hp).1
    simp only [d2,norm2,csub,dot,sub_self,zero_mul,add_zero]
    positivity
  full := fun _ _ hp _ hz => S.block hb hp
    (latticePlus ((T.core_iff hb).mp hp).1 (boxLattice _ _ _ hz)) (box_step hb hz _)

end Stock
end

end PlanarLJ.Cap.Rim
