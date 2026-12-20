import CapPolarRead
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Count.Polar
open Push Real Classical

variable {X : Config ℝ} {a b c n : Pt} {s : Sector} {M : Mesh} {α : ℝ}

def project (a n b : Pt) := dot (csub b a) n

theorem lengths (h : bond a b) : (0.98:ℝ)^2 ≤ norm2 (csub b a) ∧
    norm2 (csub b a) ≤ (1.02:ℝ)^2 := by
  change (0.98:ℝ)^2 ≤ d2 b a ∧ d2 b a ≤ (1.02:ℝ)^2
  rw [distSymm]
  constructor <;> linarith only [h.1,h.2]

theorem distinct (h : bond a b) : a ≠ b := by
  intro he
  have hv := (lengths h).1
  norm_num [he,csub,norm2,dot] at hv

theorem squares (x y : Pt) :
    (dot x y)^2 + (cross x y)^2 = norm2 x * norm2 y := by
  simp only [norm2,dot,cross]
  ring

theorem projection_bound (hn : unit n) (hb : bond a b) :
    -1.02 ≤ project a n b ∧ project a n b ≤ 1.02 := by
  have h := squares (csub b a) n
  rw [show norm2 n = 1 from hn,mul_one] at h
  unfold project
  constructor <;> nlinarith only [h,(lengths hb).2,sq_nonneg (cross (csub b a) n)]

theorem exposure (hx : Loose X) (hi : b ∈ X) (hj : c ∈ X) (hne : b ≠ c)
    (hb : bond a b) (hc : bond a c) :
    dot (csub b a) (csub c a) < norm2 (csub b a) ∧
    dot (csub b a) (csub c a) < norm2 (csub c a) := by
  have h : 2*dot (csub b a) (csub c a) =
      norm2 (csub b a) + norm2 (csub c a) - d2 b c := by
    simp only [norm2,dot,csub,d2]
    ring
  constructor <;> linarith only [h,hx b hi c hj hne,(lengths hb).1,(lengths hb).2,
    (lengths hc).1,(lengths hc).2]

theorem angle_strict (hx : Loose X) (hn : unit n)
    (hi : b ∈ X) (hj : c ∈ X) (hne : b ≠ c)
    (hb : bond a b) (hc : bond a c) (hl : angle a n b ≤ angle a n c) :
    angle a n b < angle a n c := by
  refine hl.lt_of_ne (fun he => ?_)
  obtain ⟨ht,hd⟩ := same_ray hn (distinct hb) (distinct hc) he
  obtain ⟨h₁,h₂⟩ := exposure hx hi hj hne hb hc
  have he' := squares (csub b a) (csub c a)
  rw [show cross (csub b a) (csub c a) = 0 from ht,zero_pow (by decide),add_zero,pow_two] at he'
  exact ((mul_le_mul_of_nonneg_right h₁.le hd).trans_lt
    (mul_lt_mul_of_pos_left h₂ (hd.trans_lt h₁))).ne he'

def fall (a n b : Pt) := if angle a n b < π then 1.02 + project a n b else 0

theorem bounds (hn : unit n) (hb : bond a b) :
    (0 ≤ fall a n b ∧ fall a n b ≤ 2*1.02) ∧
    (-1.02 ≤ fall a n b - project a n b ∧ fall a n b - project a n b ≤ 1.02) := by
  unfold fall
  split <;> constructor <;> constructor <;>
    linarith only [(projection_bound hn hb).1,(projection_bound hn hb).2]

/-- The falling part of the projection and its difference from the projection
are both decreasing from the cut ray. Only the short neighbours are needed. -/
theorem descending (hx : Loose X) (hn : unit n)
    (hi : b ∈ X) (hj : c ∈ X) (hb : bond a b) (hc : bond a c)
    (hl : angle a n b ≤ angle a n c) :
    fall a n c ≤ fall a n b ∧
    fall a n c - project a n c ≤ fall a n b - project a n b := by
  by_cases hne : b = c
  · subst c
    exact ⟨le_rfl,le_rfl⟩
  have hs := angle_strict hx hn hi hj hne hb hc hl
  obtain ⟨h₁,h₂⟩ := exposure hx hi hj hne hb hc
  have he : turn a b c * (project a n b - project a n c) =
      cross n (csub c a) * (norm2 (csub b a) - dot (csub b a) (csub c a)) +
      cross n (csub b a) * (norm2 (csub c a) - dot (csub b a) (csub c a)) := by
    unfold turn project norm2 dot cross
    ring
  unfold fall
  rcases lt_or_ge (angle a n c) π with ht|ht
  · have hu := hs.trans ht
    have h₀ : 0 ≤ angle a n b := (Fan.reading_bound _ _ _).1
    have hf : 0 < turn a b c := forward hn (distinct hb) (distinct hc) hs
      (by linarith only [ht,h₀])
    have hd : 0 ≤ project a n b - project a n c := by
      apply nonneg_of_mul_nonneg_right _ hf
      rw [he]
      exact add_nonneg (mul_nonneg (first hn ht) (sub_nonneg.mpr h₁.le))
        (mul_nonneg (first hn hu) (sub_nonneg.mpr h₂.le))
    rw [if_pos ht,if_pos hu]
    constructor <;> linarith only [hd]
  rw [if_neg ht.not_gt]
  rcases lt_or_ge (angle a n b) π with hu|hu
  · rw [if_pos hu]
    constructor <;> linarith only [(projection_bound hn hb).1,(projection_bound hn hc).1]
  have h₀ : angle a n c < 2*π := (Fan.reading_bound _ _ _).2
  have hf : 0 < turn a b c := forward hn (distinct hb) (distinct hc) hs
    (by linarith only [hu,h₀])
  have hd : project a n b - project a n c ≤ 0 := by
    apply nonpos_of_mul_nonpos_right _ hf
    rw [he]
    exact add_nonpos (mul_nonpos_of_nonpos_of_nonneg (second hn ht) (sub_nonneg.mpr h₁.le))
      (mul_nonpos_of_nonpos_of_nonneg (second hn hu) (sub_nonneg.mpr h₂.le))
  rw [if_neg hu.not_gt]
  exact ⟨le_rfl,by linarith only [hd]⟩

end PlanarLJ.Cap.Count.Polar
