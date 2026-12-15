import LJ.Wedges

/-! At most three edges per site, counted once. The argument applies to
all finite sets, including collinear and cocircular configurations. -/
namespace PlanarLJ.Analysis
open Std Lean.Grind Classical PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Existence PlanarLJ.Extraction
noncomputable section
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

theorem indNonnegative (p : Prop) : 0 ≤ (ind p:R) := by
  unfold ind
  split <;> grind

theorem doubleUnique {X : Config R} (hn : X.Nodup) (p : P R → P R → Prop)
    (hp : ∀ a ∈ X, ∀ b ∈ X, ∀ d ∈ X, ∀ e ∈ X, p a b → p d e → a = d ∧ b = e) :
    total2 X (fun a b => ind (p a b)) ≤ 1 := by
  let q := fun a => ∃ b ∈ X, p a b
  have hu : vsum X (fun a => (ind (q a):R)) ≤ 1 := by
    apply uniqueSum hn
    rintro a ha d hd ⟨b,hb,h⟩ ⟨e,he,g⟩
    exact (hp a ha b hb d hd e he h g).1
  apply le_trans _ hu
  apply sumCompare
  intro a ha
  rw [ind]
  split
  · exact uniqueSum hn (fun b hb c hc h g => (hp a ha b hb a ha c hc h g).2)
  · rename_i hq
    rw [← sum_zero X]
    apply sumCompare
    intro b hb
    change (ind (p a b):R) ≤ 0
    rw [ind,if_neg (show ¬p a b from fun h => hq ⟨b,hb,h⟩)]
    exact le_refl _

def claimCount (X : Config R) (t : R) (a b w : P R) :=
  (ind (Claim X t a b w true):R) + ind (Claim X t a b w false)

def degreeRight (X : Config R) (t : R) (a : P R) :=
  vsum X (fun b => (ind (Out X t a b):R))

theorem claimCap {X : Config R} {t : R} (hg : Generic X t) (hn : X.Nodup) (w : P R) :
    total2 X (fun a b => claimCount X t a b w) ≤ 2 := by
  have h (u : Bool) : total2 X (fun a b => ind (Claim X t a b w u)) ≤ 1 := by
    apply doubleUnique hn
    exact fun _ ha _ hb _ hd _ he p q => claimUnique hg ha hb hd he p q
  have h1 := h true
  have h2 := h false
  unfold total2 claimCount at *
  simp only [sum_add]
  grind

theorem bySlot {X : Config R} {t : R} {b : P R} (hb : b ∈ X) (a : P R) :
    (ind (Out X t a b):R) ≤ ind (TopEdge X t a b) + vsum X (claimCount X t a b) := by
  let f := claimCount X t a b
  have hp (w : P R) : 0 ≤ f w := by
    have h1 := indNonnegative (R := R) (Claim X t a b w true)
    have h2 := indNonnegative (R := R) (Claim X t a b w false)
    unfold f claimCount
    grind
  have hsum (Y : Config R) : 0 ≤ vsum Y f := by
    rw [← sum_zero Y]
    exact sumCompare Y _ _ (fun w _ => hp w)
  have h0 := indNonnegative (R := R) (TopEdge X t a b)
  have h1 : 0 ≤ vsum X (claimCount X t a b) := hsum X
  by_cases h : Out X t a b
  · rw [show (ind (Out X t a b):R) = 1 by rw [ind,if_pos h]]
    rcases findCharge hb h with ht|⟨w,hw,hs⟩
    · rw [ind,if_pos ht]
      grind
    have h2 : 1 ≤ f w := by
      unfold f claimCount ind
      split <;> split <;> grind
    obtain ⟨Y,hY⟩ := permSite hw
    rw [vsumPerm hY]
    change 1 ≤ ind (TopEdge X t a b) + (f w + vsum Y f)
    have := hsum Y
    grind
  rw [show (ind (Out X t a b):R) = 0 by rw [ind,if_neg h]]
  grind

theorem oneVertex {X : Config R} {t : R} (hg : Generic X t) (hn : X.Nodup) (a : P R) :
    degreeRight X t a ≤ 1+vsum X (fun w => vsum X (fun b => claimCount X t a b w)) := by
  have h0 := uniqueSum (P := TopEdge X t a) hn
    (fun _ hb _ hc h h' => topUnique hg hb hc h h')
  have h1 := sumCompare X (fun b => ind (Out X t a b))
    (fun b => ind (TopEdge X t a b) + vsum X (claimCount X t a b)) (fun _ hb => bySlot hb a)
  rw [sum_add,sum_switch X X (claimCount X t a)] at h1
  unfold degreeRight
  grind

theorem rightTotal {X : Config R} {t : R} (hg : Generic X t) (hn : X.Nodup) :
    vsum X (degreeRight X t) ≤ 3*natR X.length := by
  have h1 := sumCompare X (degreeRight X t)
    (fun a => 1 + vsum X (fun w => vsum X (fun b => claimCount X t a b w)))
    (fun a _ => oneVertex hg hn a)
  have h2 := sumCompare X (fun w => total2 X (fun a b => claimCount X t a b w))
    (fun _ => 2) (fun w _ => claimCap hg hn w)
  rw [sum_add,sumConst,sum_switch] at h1
  rw [sumConst] at h2
  unfold total2 at h2
  grind

theorem reverseEdge {X : Config R} {a b : P R} (h : Gabriel X a b) : Gabriel X b a := by
  refine ⟨Ne.symm h.1,?_,?_⟩
  · unfold short
    rw [distSymm]
    exact h.2.1
  intro z hz h1 h2
  have := h.2.2 z hz h2 h1
  rw [distSymm b a]
  grind

theorem orientEdge {X : Config R} {t : R} (hg : Generic X t) {a b : P R}
    (ha : a ∈ X) (hb : b ∈ X) :
    edgeWeight X a b = ind (Out X t a b) + ind (Out X t b a) := by
  by_cases hn : Gabriel X a b
  · have h1 := reverseEdge hn
    have h2 : sx t a ≠ sx t b := fun hh => hn.1 (hg _ ha _ hb hh)
    unfold edgeWeight ind Out
    split <;> split <;> split <;> grind
  have h1 : ¬Gabriel X b a := fun h => hn (reverseEdge h)
  unfold edgeWeight ind Out
  split <;> split <;> split <;> grind

theorem gabrielBound (X : Config R) (hn : X.Nodup) :
    total2 X (edgeWeight X) ≤ 6*natR X.length := by
  obtain ⟨t,hg⟩ := genericExists X
  have he : total2 X (edgeWeight X) =
      total2 X (fun a b => ind (Out X t a b) + ind (Out X t b a)) :=
    vsumCongr X (fun _ ha => vsumCongr X (fun _ hb => orientEdge hg ha hb))
  have hh := sum_switch X X (fun a b => (ind (Out X t a b):R))
  have hu := rightTotal hg hn
  rw [he]
  unfold total2
  simp only [sum_add]
  unfold degreeRight at hu
  grind

theorem viaKernel {root : R → R} (hr : RealField R root)
    {B : Bulk R} (k : Comparison B root) : separatedBulk B :=
  separatedByComparison hr k (fun X hn _ => gabrielBound X hn)

theorem finiteSharp {root : R → R} (hr : RealField R root) {B : Bulk R} (hb : B.correct)
    (hp : Packing11 R) (k : Comparison B root) : sharpBulk B :=
  sharpOfSeparated hr hb (packingFrom11 hr hp) (viaKernel hr k)

end
end PlanarLJ.Analysis
