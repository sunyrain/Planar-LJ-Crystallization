import LJ.Noncrossing

/-! Charge a consecutive pair of outgoing edges to the first site in
the closed sector. Each site has an upper and a lower slot. -/
namespace PlanarLJ.Analysis
open Std Lean.Grind Classical PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Existence PlanarLJ.Extraction
noncomputable section
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

def Higher (X : Config R) (t : R) (a b c : P R) :=
  Out X t a c ∧ slopeE t a b < slopeE t a c

def TopEdge (X : Config R) (t : R) (a b : P R) :=
  Out X t a b ∧ ¬∃ c ∈ X, Higher X t a b c

def inSector (t : R) (a b c w : P R) : Prop :=
  sx t a < sx t w ∧ rayY t a b (sx t w) ≤ w.2 ∧ w.2 ≤ rayY t a c (sx t w)

structure Wedge (X : Config R) (t : R) (a b c w : P R) : Prop where
  mem : c ∈ X
  lo : Out X t a b
  hi : Higher X t a b c
  consecutive : ∀ z ∈ X, Higher X t a b z → slopeE t a c ≤ slopeE t a z
  sector : inSector t a b c w
  first : ∀ z ∈ X, inSector t a b c z → sx t w ≤ sx t z
  endLo : sx t w ≤ sx t b
  endHi : sx t w ≤ sx t c

def Slot (t : R) (a b c w : P R) (up : Bool) : Prop :=
  if up then w.2 < rayY t a c (sx t w) else rayY t a b (sx t w) < w.2

def Claim (X : Config R) (t : R) (a b w : P R) (up : Bool) : Prop :=
  ∃ c, Wedge X t a b c w ∧ Slot t a b c w up

theorem slopeRay {t r : R} {a b c : P R} (ha : sx t a < r)
    (hl : slopeE t a b < slopeE t a c) : rayY t a b r < rayY t a c r := by
  have := OrderedRing.mul_lt_mul_of_pos_left hl (by grind : 0 < r-sx t a)
  unfold rayY
  grind

theorem slopeRayLe {t r : R} {a b c : P R} (ha : sx t a < r)
    (hl : slopeE t a b ≤ slopeE t a c) : rayY t a b r ≤ rayY t a c r := by
  have := OrderedRing.mul_le_mul_of_nonneg_left hl (by grind : 0 ≤ r-sx t a)
  unfold rayY
  grind

omit [Field R] [LT R] [LawfulOrderLT R] [OrderedRing R] in
theorem minSite (X : Config R) (p : P R → Prop) (f : P R → R)
    (he : ∃ a ∈ X, p a) : ∃ z ∈ X, p z ∧ ∀ y ∈ X, p y → f z ≤ f y := by
  obtain ⟨Y,Z,h,hy,hz⟩ := partition X p
  have hm : ∀ a ∈ X, p a → a ∈ Y := fun a ha hp =>
    (List.mem_append.mp (h.mem_iff.mp ha)).resolve_right (fun hh => hz a hh hp)
  obtain ⟨a,ha,hp⟩ := he
  obtain ⟨z,h1,h2⟩ := minMember Y f (hm a ha hp)
  exact ⟨z,h.mem_iff.mpr (List.mem_append.mpr (Or.inl h1)),hy z h1,
    fun y h3 h4 => h2 _ (hm _ h3 h4)⟩

theorem findCharge {X : Config R} {a b : P R} {t : R} (hb : b ∈ X)
    (ho : Out X t a b) :
    TopEdge X t a b ∨ ∃ w ∈ X, Claim X t a b w true ∨ Claim X t a b w false := by
  by_cases h : ∃ c ∈ X, Higher X t a b c
  · right
    obtain ⟨c,hc,hh,hmin⟩ := minSite X _ (slopeE t a) h
    have hl : inSector t a b c b := by
      have h1 := slopeRay ho.2 hh.2
      rw [rayEnd ho.2] at h1
      exact ⟨ho.2,by rw [rayEnd ho.2]; exact le_refl _,Preorder.le_of_lt h1⟩
    have hr : inSector t a b c c := by
      have h1 := slopeRay hh.1.2 hh.2
      rw [rayEnd hh.1.2] at h1
      exact ⟨hh.1.2,Preorder.le_of_lt h1,by rw [rayEnd hh.1.2]; exact le_refl _⟩
    obtain ⟨w,hw,ht,hfirst⟩ := minSite X (inSector t a b c) (sx t) ⟨b,hb,hl⟩
    have hwed : Wedge X t a b c w :=
      ⟨hc,ho,hh,hmin,ht,hfirst,hfirst _ hb hl,hfirst _ hc hr⟩
    refine ⟨w,hw,?_⟩
    have h1 := slopeRay ht.1 hh.2
    by_cases h2 : w.2 < rayY t a c (sx t w)
    · exact Or.inl ⟨c,hwed,h2⟩
    have h3 : rayY t a b (sx t w) < w.2 := by grind
    exact Or.inr ⟨c,hwed,h3⟩
  exact Or.inl ⟨ho,h⟩

theorem slotOverlap {X : Config R} {a b c d e f w : P R} {t : R} {up : Bool}
    (h : Wedge X t a b c w) (g : Wedge X t d e f w)
    (p : Slot t a b c w up) (q : Slot t d e f w up) :
    rayY t a b (sx t w) < rayY t d f (sx t w) ∧
    rayY t d e (sx t w) < rayY t a c (sx t w) := by
  have ⟨_,h1,h2⟩ := h.sector
  have ⟨_,h3,h4⟩ := g.sector
  cases up <;> simp only [Slot,Bool.false_eq_true,if_true,if_false] at p q <;> grind

theorem distinctStarts {X : Config R} {a b c d e f w : P R} {t : R} {up : Bool}
    (ha : a ∈ X) (hb : b ∈ X) (hd : d ∈ X) (he : e ∈ X)
    (h : Wedge X t a b c w) (g : Wedge X t d e f w)
    (p : Slot t a b c w up) (q : Slot t d e f w up) (hlt : sx t a < sx t d) : False := by
  obtain ⟨hu,hv⟩ := slotOverlap h g p q
  have hw := g.sector.1
  by_cases h1 : d.2 < rayY t a b (sx t d)
  · exact cannotSwap ha hb hd g.mem h.lo g.hi.1 hlt hw h.endLo g.endHi (Or.inr ⟨h1,hu⟩)
  by_cases h2 : rayY t a c (sx t d) < d.2
  · exact cannotSwap ha h.mem hd he h.hi.1 g.lo hlt hw h.endHi g.endLo (Or.inl ⟨h2,hv⟩)
  have := h.first d hd ⟨hlt,by grind,by grind⟩
  grind

theorem claimUnique {X : Config R} {a b d e w : P R} {t : R} {up : Bool}
    (hg : Generic X t) (ha : a ∈ X) (hb : b ∈ X) (hd : d ∈ X) (he : e ∈ X)
    (hh : Claim X t a b w up) (gg : Claim X t d e w up) : a = d ∧ b = e := by
  obtain ⟨c,h,p⟩ := hh
  obtain ⟨f,g,q⟩ := gg
  have h1 := distinctStarts ha hb hd he h g p q
  have h2 := distinctStarts hd he ha hb g h q p
  have heq := hg a ha d hd (by grind)
  subst d
  obtain ⟨hu,hv⟩ := slotOverlap h g p q
  have hr := h.sector.1
  refine ⟨rfl,slopeUnique hg hb he h.lo g.lo ?_⟩
  by_cases h3 : slopeE t a b < slopeE t a e
  · have := slopeRayLe hr (h.consecutive e he ⟨g.lo,h3⟩)
    grind
  by_cases h4 : slopeE t a e < slopeE t a b
  · have := slopeRayLe hr (g.consecutive b hb ⟨h.lo,h4⟩)
    grind
  grind

theorem topUnique {X : Config R} {a b c : P R} {t : R}
    (hg : Generic X t) (hb : b ∈ X) (hc : c ∈ X)
    (h : TopEdge X t a b) (g : TopEdge X t a c) : b = c := by
  apply slopeUnique hg hb hc h.1 g.1
  have h1 : ¬slopeE t a b < slopeE t a c := fun hs => h.2 ⟨c,hc,g.1,hs⟩
  have h2 : ¬slopeE t a c < slopeE t a b := fun hs => g.2 ⟨b,hb,h.1,hs⟩
  grind

end
end PlanarLJ.Analysis
