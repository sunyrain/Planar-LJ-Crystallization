import LJ.Frozen

/-! Existence, uniqueness and a uniform bound for the real-length
liminf defining (16), conditional on the finite bulk inequality. -/
namespace PlanarLJ.Analysis
open Std Lean.Grind Classical PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Existence PlanarLJ.Extraction
noncomputable section
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

theorem commonTail (u v : R) : ∃ t, u ≤ t ∧ v ≤ t := by
  by_cases h : u ≤ v
  · exact ⟨v,h,le_refl _⟩
  · exact ⟨u,le_refl _,by grind⟩

theorem liminfExists {root : R → R} (hr : RealField R root)
    (f : R → R) {a b L : R} (h : ∀ l, L ≤ l → a ≤ f l ∧ f l ≤ b) :
    ∃ c, lowerLimit f c ∧ a ≤ c ∧ c ≤ b := by
  let S := fun x : R => ∃ M, ∀ l, M ≤ l → x ≤ f l
  have ha : S a := ⟨L,fun l hl => (h l hl).1⟩
  have hb : ∀ x, S x → x ≤ b := by
    rintro x ⟨M,hm⟩
    obtain ⟨l,h1,h2⟩ := commonTail L M
    exact le_trans (hm l h2) (h l h1).2
  obtain ⟨c,hc,hc'⟩ := hr.1 S ⟨a,ha⟩ ⟨b,hb⟩
  refine ⟨c,⟨?_,?_⟩,hc _ ha,hc' _ hb⟩
  · intro d hd
    apply Classical.byContradiction
    intro hn
    have h1 : ∀ x, S x → x ≤ c-d := by
      rintro x ⟨M,hm⟩
      apply Classical.byContradiction
      intro hh
      exact hn ⟨M,fun l hl => le_trans (by grind : c-d ≤ x) (hm l hl)⟩
    have := hc' _ h1
    grind
  · intro d hd M
    apply Classical.byContradiction
    intro hn
    have h1 : S (c+d) := by
      refine ⟨M,?_⟩
      intro l hl
      have h2 : ¬ f l < c+d := fun h' => hn ⟨l,hl,h'⟩
      grind
    have := hc _ h1
    grind

theorem tensionExists {root : R → R} (hr : RealField R root) {B : Bulk R}
    (hb : B.correct) (hbulk : sharpBulk B) {ν : P R} (hu : unit ν) :
    ∃ c, tension B root ν c ∧ -442368 ≤ c ∧ c ≤ 442368 := by
  have h : ∀ l : R, ∃ v, 1 ≤ l → cellInf B root ν l v := by
    intro l
    by_cases hl : 1 ≤ l
    · obtain ⟨v,hv⟩ := finiteCell hr hb hu (by grind : 0 < l)
      exact ⟨v,fun _ => hv⟩
    · exact ⟨0,fun h => False.elim (hl h)⟩
  let f := fun l => Classical.choose (h l)
  have hf : ∀ l, 1 ≤ l → cellInf B root ν l (f l) := fun l => Classical.choose_spec (h l)
  have hg : ∀ l : R, 1 ≤ l → -442368 ≤ f l/l ∧ f l/l ≤ 442368 := by
    intro l hl
    have h1 := linearLower hr hb hbulk hu hl (hf l hl)
    have h2 := linearUpper hr hb hu hl (hf l hl)
    have hp : 0 < l := by grind
    have he := divCancel (f l) l hp
    constructor <;> apply posCancel hp <;> grind
  obtain ⟨c,hc,h1,h2⟩ := liminfExists hr (fun l => f l/l) hg
  exact ⟨c,⟨f,⟨1,by grind,hf⟩,hc⟩,h1,h2⟩

theorem infUnique {S : R → Prop} {a b : R} (ha : realInf S a)
    (hb : realInf S b) : a = b := by
  have h1 := infLower hb ha.1
  have h2 := infLower ha hb.1
  grind

theorem liminfLe {f g : R → R} {c d M : R} (hf : lowerLimit f c) (hg : lowerLimit g d)
    (he : ∀ l, M ≤ l → f l ≤ g l) : c ≤ d := by
  apply Classical.byContradiction
  intro hn
  have hp : 0 < (c-d)/2 := Compact.halfPos (by grind)
  obtain ⟨L,hL⟩ := hf.1 _ hp
  obtain ⟨u,h1,h2⟩ := commonTail M L
  obtain ⟨l,hl,hh⟩ := hg.2 _ hp u
  have h3 := hL l (le_trans h2 hl)
  have h4 := he l (le_trans h1 hl)
  have h5 := twiceHalf (c-d)
  grind

theorem tensionUnique {root : R → R} {B : Bulk R} {ν : P R} {c d : R}
    (hc : tension B root ν c) (hd : tension B root ν d) : c = d := by
  obtain ⟨f,⟨u,_,hu⟩,hf⟩ := hc
  obtain ⟨g,⟨v,_,hv⟩,hg⟩ := hd
  obtain ⟨M,h1,h2⟩ := commonTail u v
  have he : ∀ l, M ≤ l → f l/l = g l/l := by
    intro l hl
    rw [infUnique (hu l (le_trans h1 hl)).2 (hv l (le_trans h2 hl)).2]
  have h3 := liminfLe (M := M) hf hg (fun l hl => by rw [he l hl]; exact le_refl _)
  have h4 := liminfLe (M := M) hg hf (fun l hl => by rw [he l hl]; exact le_refl _)
  grind

def CellLaw (B : Bulk R) (root : R → R) (c : P R → R) : Prop :=
  ∀ ν, unit ν → tension B root ν (c ν)

theorem cellLawExists {root : R → R} (hr : RealField R root) {B : Bulk R}
    (hb : B.correct) (hbulk : sharpBulk B) : ∃ c, CellLaw B root c := by
  have h : ∀ ν, ∃ a, unit ν → tension B root ν a := by
    intro ν
    by_cases hu : unit ν
    · obtain ⟨c,hc,_⟩ := tensionExists hr hb hbulk hu
      exact ⟨c,fun _ => hc⟩
    exact ⟨0,fun h => False.elim (hu h)⟩
  exact ⟨fun ν => Classical.choose (h ν),fun ν => Classical.choose_spec (h ν)⟩

theorem wulffBounded (c : P R → R) : ∃ r : R, ∀ x, wulff c x → norm2 x < r := by
  let a := c (1,0)
  let b := c (-1,0)
  let d := c (0,1)
  let e := c (0,-1)
  refine ⟨a*a+b*b+d*d+e*e+1,?_⟩
  intro x hx
  have h1 := hx (1,0) (by unfold unit norm2 dot; simp only; grind)
  have h2 := hx (-1,0) (by unfold unit norm2 dot; simp only; grind)
  have h3 := hx (0,1) (by unfold unit norm2 dot; simp only; grind)
  have h4 := hx (0,-1) (by unfold unit norm2 dot; simp only; grind)
  have key : ∀ u v t : R, t ≤ u → -t ≤ v → t*t ≤ u*u + v*v := by
    intro u v t hu hv
    have hu' := OrderedRing.sq_nonneg (a := u)
    have hv' := OrderedRing.sq_nonneg (a := v)
    by_cases ht : 0 ≤ t
    · have := squareMono ht hu
      grind
    · have := squareMono (by grind : 0 ≤ -t) hv
      grind
  simp only [dot] at h1 h2 h3 h4
  have hh := key a b x.1 (by unfold a; grind) (by unfold b; grind)
  have hk := key d e x.2 (by unfold d; grind) (by unfold e; grind)
  unfold norm2 dot
  grind

end
end PlanarLJ.Analysis
