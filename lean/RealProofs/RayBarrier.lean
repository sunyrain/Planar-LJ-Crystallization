import GridBridge
import LJ.Gabriel
open PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction
noncomputable section
namespace PlanarLJ.RealCheck

/-- The two strict vertical orders in the generic sweep frame. -/
def htSide (up : Bool) (y : ℝ) : ℝ := if up then y else -y

def elev (u : Bool) (t : ℝ) (a b : Pt) (x : ℝ) := htSide u (rayY t a b x)

private theorem extrapolate (u : Bool) (t : ℝ) (a b c d : Pt)
    {r s w : ℝ} (hr : r < s) (hs : s < w)
    (hs₀ : elev u t c d s ≤ elev u t a b s)
    (hw : elev u t a b w < elev u t c d w) :
    elev u t c d r < elev u t a b r := by
  have he (p q : Pt) :
      (w-r)*elev u t p q s = (w-s)*elev u t p q r + (s-r)*elev u t p q w := by
    cases u <;> simp only [elev,htSide,Bool.false_eq_true,if_false,if_true] <;>
      linarith only [rayRelation p q t s w r]
  by_contra! hn
  linarith only [he a b, he c d, mul_le_mul_of_nonneg_left hs₀ (sub_nonneg.mpr (hr.trans hs).le),
    mul_le_mul_of_nonneg_left hn (sub_nonneg.mpr hs.le),
    mul_lt_mul_of_pos_left hw (sub_pos.mpr hr)]

theorem ray_start (u : Bool) (t : ℝ) (p q : Pt) :
    elev u t p q (sx t p) = htSide u p.2 := by simp [elev,rayY]

theorem ray_end (u : Bool) {t : ℝ} {p q : Pt} (h : sx t p < sx t q) :
    elev u t p q (sx t q) = htSide u q.2 := by rw [elev,rayEnd h]

/-- When the second edge starts later, it cannot go from below to above. -/
private theorem no_overtake {X : Config ℝ} {t s : ℝ} {a b c d : Pt}
    (u : Bool) (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X) (hd : d ∈ X)
    (h : Out X t a b) (g : Out X t c d)
    (h₁ : sx t a < sx t c) (h₂ : sx t c < s) (h₃ : s ≤ sx t b) (h₄ : s ≤ sx t d)
    (left : htSide u c.2 < elev u t a b (sx t c))
    (right : elev u t a b s < elev u t c d s) : False := by
  apply cannotSwap ha hb hc hd h g h₁ h₂ h₃ h₄
  cases u <;> simp only [elev,htSide,Bool.false_eq_true,if_false,if_true] at left right
  · exact Or.inl ⟨neg_lt_neg_iff.mp left,neg_lt_neg_iff.mp right⟩
  · exact Or.inr ⟨left,right⟩

/-- A top (or bottom) edge at s retains its order relative to all
other edges already present at s, as long as both continue. -/
theorem no_pass {X : Config ℝ} {t s w : ℝ} {a b c d : Pt}
    (u : Bool) (hg : Generic X t) (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X) (hd : d ∈ X)
    (h : Out X t a b) (g : Out X t c d)
    (ha' : sx t a < s) (hc' : sx t c < s)
    (hs : s ≤ w) (hb' : w ≤ sx t b) (hd' : w ≤ sx t d)
    (hs₀ : elev u t c d s ≤ elev u t a b s)
    (hw : elev u t a b w < elev u t c d w) : False := by
  have hl : s < w := hs.lt_of_ne (by intro e; subst w; exact hw.not_ge hs₀)
  have he := fun {r : ℝ} (hr : r < s) => extrapolate u t a b c d hr hl hs₀ hw
  rcases lt_trichotomy (sx t a) (sx t c) with hlt|heq|hgt
  · have h1 := he hc'
    rw [ray_start] at h1
    exact no_overtake u ha hb hc hd h g hlt (hc'.trans hl) hb' hd' h1 hw
  · have eq := hg _ ha _ hc heq
    subst c
    have h1 := he ha'
    rw [ray_start,ray_start] at h1
    exact lt_irrefl _ h1
  · have h1 := he ha'
    rw [ray_start] at h1
    apply cannotSwap hc hd ha hb g h hgt (ha'.trans hl) hd' hb'
    cases u <;> simp only [elev,htSide,Bool.false_eq_true,if_false,if_true] at h1 hw
    · exact Or.inr ⟨neg_lt_neg_iff.mp h1,neg_lt_neg_iff.mp hw⟩
    · exact Or.inl ⟨h1,hw⟩

def Vacant (X : Config ℝ) (t : ℝ) (u : Bool) (w : Pt) :=
  ∀ a ∈ X, ∀ b ∈ X, ¬ Claim X t a b w u

/-- A charged upper or lower slot is strictly shielded by an edge. -/
theorem shield {X : Config ℝ} {t : ℝ} (hg : Generic X t)
    {w : Pt} (hw : w ∈ X) {u : Bool} (h : ¬ Vacant X t u w) :
    ∃ a ∈ X, ∃ b ∈ X, Out X t a b ∧ sx t a < sx t w ∧ sx t w < sx t b ∧
        htSide u w.2 < elev u t a b (sx t w) := by
  unfold Vacant at h
  push_neg at h
  obtain ⟨a,ha,b,hb,c,H,hu⟩ := h
  have hh {q : Pt} (hq : q ∈ X) (ho : Out X t a q) (he : sx t w ≤ sx t q)
      (h' : htSide u w.2 < elev u t a q (sx t w)) : sx t w < sx t q := by
    apply he.lt_of_ne
    intro eq
    have hq' := hg _ hw _ hq eq
    subst q
    rw [ray_end u ho.2] at h'
    exact lt_irrefl _ h'
  cases u
  · have h' : htSide false w.2 < elev false t a b (sx t w) := by
      simpa [htSide,elev,Slot] using hu
    exact ⟨a,ha,b,hb,H.lo,H.sector.1,hh hb H.lo H.endLo h',h'⟩
  · have h' : htSide true w.2 < elev true t a c (sx t w) := by
      simpa [htSide,elev,Slot] using hu
    exact ⟨a,ha,c,H.mem,H.hi.1,H.sector.1,hh H.mem H.hi.1 H.endHi h',h'⟩


/-- Every vertical line meeting an edge (left endpoint excluded) has
a free slot on each side at a vertex to its right. The vertex can be
chosen no farther right than the end of the selected extremal edge. -/
theorem free_slot {X : Config ℝ} {t s : ℝ} (hg : Generic X t) (u : Bool)
    (hit : ∃ a ∈ X, ∃ b ∈ X, Out X t a b ∧ sx t a < s ∧ s ≤ sx t b) :
    ∃ w ∈ X, Vacant X t u w ∧ s ≤ sx t w ∧
      ∃ a ∈ X, ∃ b ∈ X, Out X t a b ∧ sx t a < s ∧ sx t w ≤ sx t b := by
  classical
  let E := (X.toFinset ×ˢ X.toFinset).filter (fun e =>
    Out X t e.1 e.2 ∧ sx t e.1 < s ∧ s ≤ sx t e.2)
  have mem (a b : Pt) : (a,b) ∈ E ↔
      (a ∈ X ∧ b ∈ X) ∧ Out X t a b ∧ sx t a < s ∧ s ≤ sx t b := by
    simp [E]
  have hne : E.Nonempty := by
    obtain ⟨a,ha,b,hb,h⟩ := hit
    exact ⟨(a,b),(mem a b).mpr ⟨⟨ha,hb⟩,h⟩⟩
  obtain ⟨⟨a,b⟩,hm,hmax⟩ :=
    Finset.exists_max_image E (fun e => elev u t e.1 e.2 s) hne
  obtain ⟨⟨ha,hb⟩,h,ha',hb'⟩ := (mem a b).mp hm
  let above (w : Pt) := s ≤ sx t w ∧ sx t w ≤ sx t b ∧ elev u t a b (sx t w) ≤ htSide u w.2
  have htop : above b := ⟨hb',le_rfl,(ray_end u h.2).le⟩
  obtain ⟨w,hw,⟨hs,hw',hw''⟩,hmin⟩ := minSite X above (sx t) ⟨b,hb,htop⟩
  refine ⟨w,hw,?_,hs,a,ha,b,hb,h,ha',hw'⟩
  by_contra hcharge
  obtain ⟨c,hc,d,hd,g,hc',hd',hgt⟩ := shield hg hw hcharge
  have he := hw''.trans_lt hgt
  rcases lt_or_ge (sx t c) s with hcl|hcr
  · have hcd := (mem c d).mpr ⟨⟨hc,hd⟩,g,hcl,hs.trans hd'.le⟩
    exact no_pass u hg ha hb hc hd h g ha' hcl hs hw' hd'.le (hmax _ hcd) he
  · have hc'' : htSide u c.2 < elev u t a b (sx t c) := by
      by_contra! hno
      exact hc'.not_ge (hmin c hc ⟨hcr,hc'.le.trans hw',hno⟩)
    exact no_overtake u ha hb hc hd h g (ha'.trans_le hcr) hc' hw' hd'.le hc'' he

end PlanarLJ.RealCheck
