import LJ.Attraction

/-! Rotated strips, half-open rectangles and a summable boundary estimate. -/
namespace PlanarLJ.Analysis
open Std Lean.Grind Classical PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Existence PlanarLJ.Extraction
noncomputable section
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

def Axes (f g : P R → R) : Prop :=
  ∀ x y, (f x - f y)^2 + (g x - g y)^2 = d2 x y

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem frame {ν : P R} (hu : unit ν) : Axes (fun x => dot x ν) (cross ν) := by
  intro x y
  have h := congrArg (fun t => t*d2 x y) (show norm2 ν = 1 from hu)
  unfold d2 csub norm2 dot cross at *
  simp only at *
  grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem reverseFrame {f g : P R → R} (h : Axes f g) : Axes g f := by
  intro x y
  have := h x y
  grind

theorem projections {f g : P R → R} (h : Axes f g) {x y : P R}
    {t : R} (ht : 0 ≤ t) (hd : d2 x y ≤ t*t) :
    (-t ≤ f x-f y ∧ f x-f y ≤ t) ∧ (-t ≤ g x-g y ∧ g x-g y ≤ t) := by
  have hh := h x y
  have h1 := OrderedRing.sq_nonneg (a := f x-f y)
  have h2 := OrderedRing.sq_nonneg (a := g x-g y)
  exact ⟨coordBound ht (by grind),coordBound ht (by grind)⟩

theorem rotatedCell {f g : P R → R} (ax : Axes f g) {s u v : R} (hs : 0 < s) {X : Config R} (hx : Sep s X)
    (h : ∀ x ∈ X, column f s u 1 x ∧ column g s v 1 x) :
    X.length ≤ 1 := by
  cases X with
  | nil => exact Nat.zero_le _
  | cons x X =>
    cases X with
    | nil => exact Nat.le_refl _
    | cons y xs =>
      have h1 : x ∈ x::y::xs := List.mem_cons_self
      have h2 : y ∈ x::y::xs := List.mem_cons_of_mem _ List.mem_cons_self
      have hn : x ≠ y := fun he => (List.nodup_cons.mp hx.1).1
        (List.mem_cons.mpr (Or.inl he))
      have hc := hx.2 x h1 y h2 hn
      have hf := colSmall (h x h1).1 (h y h2).1
      have hg := colSmall (h x h1).2 (h y h2).2
      have hp := OrderedRing.mul_pos hs hs
      have he := ax x y
      grind

def Cap (p : P R → Prop) (n : Nat) : Prop :=
  ∀ X : Config R, Sep (1/2) X → (∀ x ∈ X, p x) → X.length ≤ n

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem capOr {p q : P R → Prop} {a b : Nat} (hp : Cap p a) (hq : Cap q b) :
    Cap (fun x => p x ∨ q x) (a+b) := by
  intro X hs hx
  obtain ⟨Y,Z,h,hy,hz⟩ := partition X p
  obtain ⟨sy,sz,ys,zs⟩ := sepPart hs h
  rw [lengthPart h]
  exact Nat.add_le_add (hp Y sy hy) (hq Z sz (fun z hm => (hx z (zs z hm)).resolve_left (hz z hm)))

def strip (f g : P R → R) (l a : R) (x : P R) : Prop :=
  a ≤ 2*f x ∧ 2*f x ≤ a+4 ∧ -l ≤ 2*g x ∧ 2*g x ≤ l

theorem stripCap {f g : P R → R} (ax : Axes f g) {l : R}
    {m : Nat} (hm : 0 < m) (hl : l ≤ natR m) (a : R) :
    Cap (strip f g l a) (6*(3*m)) := by
  let s : R := 1/2
  let u : R := 3*a/2
  let v : R := (-3*l)/2
  have hs : 2*s = 1 := twiceHalf _
  have hu : 2*u = 3*a := twiceHalf _
  have hv : 2*v = -3*l := twiceHalf _
  have hs' : 0 < s := by grind
  have h6 : (natR 6:R) = 6 := by change (0:R)+1+1+1+1+1+1 = 6; grind
  intro X hx hh
  have h : ∀ x ∈ X, column f s u 6 x ∧ column g s v (3*m) x := by
    intro x hmem
    obtain ⟨a1,a2,a3,a4⟩ := hh x hmem
    have h1 := congrArg (fun z => z*natR m) hs
    unfold column
    rw [natMul,nr3,h6]
    grind
  apply columnCount f (column g s v (3*m)) (3*m) hs' _ 6 (by decide) u X hx h
  intro t Y hy hp
  have h1 : Y.length ≤ (3*m)*1 := by
    apply columnCount g (column f s t 1) 1 hs' _ (3*m) (by omega) v Y hy
      (fun x hmem => (hp x hmem).symm)
    intro b Z hz hh'
    exact rotatedCell ax hs' hz (fun x hx' => (hh' x hx').symm)
  omega

/-- b is l for the entire square and zero for its negative half. -/
def Deep (ν : P R) (l b : R) (j : Nat) (x : P R) : Prop :=
  -l+4*natR j ≤ 2*dot x ν ∧ 2*dot x ν < b-4*natR j ∧
  -l+4*natR j ≤ 2*cross ν x ∧ 2*cross ν x < l-4*natR j

theorem layerCount {ν : P R} (hu : unit ν) {l b : R} (hb : b ≤ l)
    {m : Nat} (hm : 0 < m) (hl : l ≤ natR m) (j : Nat) :
    Cap (fun x => Deep ν l b j x ∧ ¬Deep ν l b (j+1) x) (72*m) := by
  let a := -l+4*(natR j:R)
  let u := b-4*(natR j:R)-4
  let v := l-4*(natR j:R)-4
  have h1 := stripCap (frame hu) hm hl
  have h2 := stripCap (reverseFrame (frame hu)) hm hl
  have h := capOr (capOr (h1 a) (h1 u)) (capOr (h2 a) (h2 v))
  intro X hx hh
  have he : 72*m = 6*(3*m)+6*(3*m)+(6*(3*m)+6*(3*m)) := by omega
  rw [he]
  apply h X hx
  intro x hm'
  obtain ⟨h3,h4⟩ := hh x hm'
  have ht := natNonneg (R := R) j
  unfold Deep at h3 h4
  rw [embedSucc] at h4
  unfold strip a u v
  grind

theorem nearNat {root : R → R} (hr : RealField R root) {l : R} (hl : 1 ≤ l) :
    ∃ m : Nat, 0 < m ∧ l ≤ natR m ∧ (natR m:R) ≤ 2*l := by
  obtain ⟨k,hk⟩ := hr.2.1 l
  induction k with
  | zero => change l < 0 at hk; grind
  | succ k ih =>
    by_cases h : l < natR k
    · exact ih h
    rw [embedSucc] at hk
    exact ⟨k+1,by omega,by rw [embedSucc]; grind,by rw [embedSucc]; grind⟩

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem nr72 : (natR 72:R) = 72 := by
  have h : (natR 8:R) = 8 := by change (0:R)+1+1+1+1+1+1+1+1 = 8; grind
  rw [show 72 = 8*(3*3) by decide,natMul,natMul,nr3,h]
  grind

theorem sumLayers {ν : P R} (hu : unit ν) {l b : R} (hb : b ≤ l)
    {m : Nat} (hm : 0 < m) (hl : l ≤ natR m) (f : P R → R)
    (t j : Nat) (hj : m ≤ j+t) (X : Config R) (hs : Sep (1/2) X)
    (hx : ∀ x ∈ X, Deep ν l b j x)
    (hf : ∀ i, ∀ x ∈ X, Deep ν l b i x → f x ≤ 4 * err i) :
    vsum X f + (288*natR m)*vsum (List.range j) err ≤ 288*natR m*1536 := by
  induction t generalizing j X with
  | zero =>
    have h1 := natOrder (R := R) (show m ≤ j by omega)
    have ht := natNonneg (R := R) j
    have he : X = [] := by
      cases X with
      | nil => rfl
      | cons x xs =>
        obtain ⟨_,_,h3,h4⟩ := hx x List.mem_cons_self
        grind
    rw [he]
    have hmp := natPos (R := R) hm
    have h2 := OrderedRing.mul_le_mul_of_nonneg_left (errTotal j) (by grind : 0 ≤ 288*(natR m:R))
    change 0 + _ ≤ _
    grind
  | succ t ih =>
    obtain ⟨Y,Z,hp,hy,hz⟩ := partition X (Deep ν l b (j+1))
    obtain ⟨sy,sz,ys,zs⟩ := sepPart hs hp
    have h1 := ih (j+1) (by omega) Y sy hy (fun i x h => hf i x (ys x h))
    rw [addLast] at h1
    have h2 := layerCount hu hb hm hl j Z sz (fun x h => ⟨hx x (zs x h),hz x h⟩)
    have h3 := sumCompare Z f (fun _ => 4*(err j:R))
      (fun x h => hf j x (zs x h) (hx x (zs x h)))
    rw [sumConst] at h3
    have he := errPos (R := R) j
    have h4 := OrderedRing.mul_le_mul_of_nonneg_right (natOrder h2) (by grind : 0 ≤ 4*(err j:R))
    rw [natMul,nr72] at h4
    rw [vsumPerm hp,appendSum]
    grind

theorem boundarySum {root : R → R} (hr : RealField R root) {ν : P R}
    (hu : unit ν) {l b : R} (hl : 1 ≤ l) (hb : b ≤ l) (f : P R → R)
    (X : Config R) (hs : Sep (1/2) X) (hx : ∀ x ∈ X, Deep ν l b 0 x)
    (hf : ∀ i, ∀ x ∈ X, Deep ν l b i x → f x ≤ 4 * err i) :
    vsum X f ≤ 884736*l := by
  obtain ⟨m,hm,h1,h2⟩ := nearNat hr hl
  have h := sumLayers hu hb hm h1 f m 0 (by omega) X hs hx hf
  have hz : vsum (List.range 0) (err (R := R)) = 0 := rfl
  rw [hz] at h
  grind

theorem cellSep {root : R → R} {B : Bulk R} {ν : P R} {l : R} {X : Config R}
    (hx : admissibleCell B root ν l X) : Sep (1/2) X := by
  have hh : 2*((1:R)/2) = 1 := twiceHalf _
  have hsq := congrArg (fun z => z*z) hh
  refine ⟨hx.1,?_⟩
  intro a ha b hb hn
  have hd := hx.2.2.2 a b (Or.inl ha) (Or.inl hb) hn
  grind

end
end PlanarLJ.Analysis
