import CapRimLocal
import CapRimBudget
noncomputable section
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
namespace PlanarLJ.Cap.Rim

section
variable {B : Bulk ℝ} {Y : Layer} {A : Frame} {ν x y c p q z v τ : Pt}
variable {R : ℝ} {m k : ℕ} {G : Gauge ν R m} {E : Set Pt} {i : Fin k}

/-- Macroscopic square centre, crystal frame, and local outward normal. -/
structure View where
  p : Pt
  e : Pt
  direction : unit e
  ν : Pt
  normal : unit ν

theorem translated_d2 (x y q : Pt) : d2 (csub x q) (csub y q) = d2 x y := by
  simp [d2,csub]

theorem dist_of_d2 {a : ℝ} (ha : 0 ≤ a) (hd : d2 x y ≤ a^2) : dist x y ≤ a :=
  le_of_sq_le_sq ((d2_sup x y).1.trans hd) ha

namespace View
variable (V : View) {r : ℝ} {d : Pt}

def center (Y : Layer) := axes V.e (preimageY Y V.p)

def capture (Y : Layer) : Frame where
  place y := csub (axes V.e y) (V.center Y)
  iso x y := (translated_d2 _ _ _).trans (axes_d2 V.direction x y)

def localAt (Y : Layer) (x : Pt) := (V.capture Y).place (preimageY Y x)
def image (x : Pt) := axes V.ν (axes V.e (csub x V.p))
def radial (x : Pt) := ‖V.image x‖
def model (x : Pt) := if (V.image x).1 < 0 then sixth V.e else origin
def loss (z : Pt → Pt) (r : ℝ) := ∫ x in Metric.closedBall V.p (8*r), dist (z x) (V.model x)

def Trace (z : Pt → Pt) := ∀ a : ℝ, 0 < a →
  ∀ᶠ r in 𝓝[>] (0:ℝ), V.loss z r ≤ a*r^2

theorem image_d2 (x y : Pt) : d2 (V.image x) (V.image y) = d2 x y := by
  rw [image,image,axes_d2 V.normal,axes_d2 V.direction,translated_d2]

theorem image_local (Y : Layer) (x : Pt) :
    axes V.ν (V.localAt Y x) = scale (1/Y.ε) (V.image x) := by
  change axes V.ν (csub (axes V.e (preimageY Y x)) (axes V.e (preimageY Y V.p))) = _
  rw [← axes_sub,show csub (preimageY Y x) (preimageY Y V.p) =
    scale (1/Y.ε) (csub x V.p) by ext <;> simp [preimageY,csub,plusP,scale] <;> ring,
    axes_scale,axes_scale,image]

theorem image_center : V.image V.p = (0:Pt) := by
  ext <;> simp [image,axes,dot,cross,csub]

theorem radial_lip (x y : Pt) : |V.radial x-V.radial y| ≤ 2*dist x y := by
  apply (abs_norm_sub_norm_le _ _).trans
  rw [← dist_eq_norm]
  apply dist_of_d2 (by positivity)
  rw [V.image_d2]
  nlinarith only [(d2_sup x y).2,sq_nonneg (dist x y)]

theorem dist_center (x : Pt) : dist x V.p ≤ 2*V.radial x := by
  apply dist_of_d2 (by unfold radial; positivity)
  rw [← V.image_d2,V.image_center]
  have h := (d2_sup (V.image x) 0).2
  rw [dist_zero_right] at h
  unfold radial
  nlinarith only [h,sq_nonneg ‖V.image x‖]

theorem radial_local (Y : Layer) (x : Pt) :
    radius V.ν (V.localAt Y x) = V.radial x / Y.ε := by
  have hh : radius V.ν (V.localAt Y x) = ‖axes V.ν (V.localAt Y x)‖ := by
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]; rfl
  rw [hh,V.image_local]
  change ‖(1/Y.ε) • V.image x‖ = _
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (one_div_pos.mpr Y.pos),radial]
  ring

def sample (Y : Layer) (m : ℕ) (c : Pt) :=
  plusP V.p (rot V.e (rot V.ν (scale (Y.ε*pitch m) c)))

def probe (Y : Layer) (m : ℕ) (c : Pt) :=
  Metric.closedBall (V.sample Y m c) (Y.ε*pitch m/8)

theorem sample_image (Y : Layer) (m : ℕ) (c : Pt) :
    V.image (V.sample Y m c) = scale (Y.ε*pitch m) c := by
  rw [image,sample,show ∀ z, csub (plusP V.p z) V.p = z from
    fun z => by ext <;> simp [csub,plusP],axes_rot V.direction,axes_rot V.normal]

theorem gap_image (Y : Layer) (m : ℕ) (c x : Pt) :
    gap V.ν m c (V.localAt Y x) = dist (V.image x) (V.image (V.sample Y m c)) / Y.ε := by
  rw [gap,V.image_local,V.sample_image]
  have he : (pitch m • c : Pt) = (1/Y.ε) • scale (Y.ε*pitch m) c := by
    have := Y.pos
    ext <;> simp [scale] <;> field_simp
  rw [he]
  change dist ((1/Y.ε) • V.image x) _ = _
  rw [dist_smul₀,Real.norm_eq_abs,abs_of_pos (one_div_pos.mpr Y.pos)]
  ring

theorem probe_gap (hx : x ∈ V.probe Y m c) :
    gap V.ν m c (V.localAt Y x) ≤ pitch m/4 := by
  rw [V.gap_image,div_le_iff₀ Y.pos]
  have h₀ := Y.pos
  have hp := pitch_pos m
  apply dist_of_d2 (by positivity)
  rw [V.image_d2]
  have he := pow_le_pow_left₀ (dist_nonneg (x:=x)) (Metric.mem_closedBall.mp hx) 2
  nlinarith only [(d2_sup x (V.sample Y m c)).2,he,sq_nonneg (Y.ε*pitch m)]


theorem probe_inside (hr : 10*pitch m ≤ r/Y.ε) (hc : c ∈ master (r/Y.ε) m)
    (hx : x ∈ V.probe Y m c) : x ∈ Metric.closedBall V.p (8*r) := by
  have hh := V.probe_gap hx
  rw [V.gap_image,div_le_iff₀ Y.pos] at hh
  have h₁ := norm_sub_norm_le (V.image x) (V.image (V.sample Y m c))
  rw [← dist_eq_norm] at h₁
  obtain ⟨_,_,h₂,h₃⟩ := mem_master.mp hc
  have hk : ‖V.image (V.sample Y m c)‖ ≤ 2*r := by
    rw [V.sample_image]
    change ‖(Y.ε*pitch m) • c‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (mul_pos Y.pos (pitch_pos m)),
      mul_comm,← le_div_iff₀ (mul_pos Y.pos (pitch_pos m)),← div_div]
    rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,mul_div_assoc]
    exact max_le h₂ h₃
  rw [Metric.mem_closedBall]
  apply (V.dist_center x).trans
  unfold radial
  linarith only [hh,h₁,hk,(le_div_iff₀ Y.pos).mp hr,mul_pos Y.pos (pitch_pos m)]

theorem probe_disjoint (hc : c ∈ master R m) (hd : d ∈ master R m) (hne : c ≠ d) (Y : Layer) :
    Disjoint (V.probe Y m c) (V.probe Y m d) := by
  obtain ⟨hc₁,hc₂,_⟩ := mem_master.mp hc
  obtain ⟨hd₁,hd₂,_⟩ := mem_master.mp hd
  have hs : 1 ≤ dist c d := by
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
    by_cases h : c.1 = d.1
    · exact le_max_of_le_right (tick_dist hc₂ hd₂ (fun e => hne (Prod.ext h e)))
    exact le_max_of_le_left (tick_dist hc₁ hd₁ h)
  rw [Set.disjoint_left]
  intro x hx hy
  have hh := dist_triangle_left (pitch m • c) (pitch m • d) (axes V.ν (V.localAt Y x))
  rw [dist_smul₀,Real.norm_eq_abs,abs_of_pos (pitch_pos m)] at hh
  have ht := mul_le_mul_of_nonneg_left hs (pitch_pos m).le
  exact (show pitch m < pitch m from calc
    pitch m ≤ pitch m*dist c d := by simpa using ht
    _ ≤ _ := hh
    _ ≤ _ := add_le_add (V.probe_gap hx) (V.probe_gap hy)
    _ < _ := by linarith [pitch_pos m]).false

theorem probe_near (hx : x ∈ V.probe Y m c) (hq : gap V.ν m c q ≤ 2*pitch m) :
    d2 q (V.localAt Y x) ≤ (8*pitch m)^2 := by
  have hh : dist (axes V.ν q) (axes V.ν (V.localAt Y x)) ≤ 3*pitch m := by
    apply (dist_triangle_right _ _ (pitch m • c)).trans
    exact (add_le_add hq (V.probe_gap hx)).trans (by linarith [pitch_pos m])
  have h := (d2_sup (axes V.ν q) (axes V.ν (V.localAt Y x))).2
  rw [axes_d2 V.normal] at h
  nlinarith only [h,pow_le_pow_left₀ dist_nonneg hh 2,sq_nonneg (pitch m)]

theorem probe_solid (hx : x ∈ V.probe Y m c) (hc : c.1 < -2)
    (hm : Matched B Y m V.e (preimageY Y x)) :
    ∃ t, Solid B Y (V.capture Y) V.ν m c t := by
  obtain ⟨t,hf,hg⟩ := hm
  refine ⟨csub t (V.center Y),?_,?_,?_⟩
  · intro q hq
    linarith only [(abs_le.mp (gap_le.mp hq).1).2,mul_lt_mul_of_pos_left hc (pitch_pos m)]
  · intro q hq hl
    have hd := V.probe_near hx hq
    have hh : d2 (plusP q (V.center Y)) (axes V.e (preimageY Y x)) ≤ (8*pitch m)^2 := by
      rw [← translated_d2 _ _ (V.center Y),
        show csub (plusP q (V.center Y)) (V.center Y) = q by ext <;> simp [csub,plusP]]
      exact hd
    rw [show csub q (csub t (V.center Y)) = csub (plusP q (V.center Y)) t by
      ext <;> simp [plusP,csub] <;> ring] at hl
    obtain ⟨y,hy,hy'⟩ := hf _ hh hl
    refine ⟨y,hy,?_⟩
    rw [← translated_d2 _ _ (V.center Y),
      show csub (plusP q (V.center Y)) (V.center Y) = q by ext <;> simp [csub,plusP]] at hy'
    exact hy'
  intro y hy hq
  have hd := V.probe_near hx hq
  rw [localAt,(V.capture Y).iso] at hd
  obtain ⟨q,hl,hq'⟩ := hg _ hy hd
  refine ⟨csub q (V.center Y),?_,(translated_d2 _ _ _).trans_le hq'⟩
  rwa [show csub (csub q (V.center Y)) (csub t (V.center Y)) =
      csub q t by ext <;> simp [csub]]

theorem probe_vacuum (hx : x ∈ V.probe Y m c) (hc : 2 < c.1)
    (hm : EmptyNear Y m (preimageY Y x)) : Vacuum Y (V.capture Y) V.ν m c := by
  constructor
  · intro q hq
    linarith only [(abs_le.mp (gap_le.mp hq).1).1,mul_lt_mul_of_pos_left hc (pitch_pos m)]
  intro y hy
  by_contra! hh
  have hd := V.probe_near hx hh
  rw [localAt,(V.capture Y).iso] at hd
  exact (hm _ hy).not_ge hd

theorem probe_mismatch {Z : Pt → Pt} {δ : ℝ} (hx : x ∈ V.probe Y m c)
    (hc : 2 < |c.1|) (hb : broken B Y (V.capture Y) V.ν m c)
    (hv : dist (Z x) origin < δ → EmptyNear Y m (preimageY Y x))
    (hs : dist (Z x) (sixth V.e) < δ → Matched B Y m V.e (preimageY Y x)) :
    δ ≤ dist (Z x) (V.model x) := by
  have hh := (gap_le.mp (V.probe_gap hx)).1
  change |(axes V.ν (V.localAt Y x)).1-pitch m*c.1| ≤ _ at hh
  rw [V.image_local,abs_le] at hh
  simp only [scale] at hh
  have hp := one_div_pos.mpr Y.pos
  by_contra! hd
  rcases lt_abs.mp hc with h|h
  · have he : ¬(V.image x).1 < 0 := fun he => by
      linarith only [hh.1,mul_lt_mul_of_pos_left h (pitch_pos m),pitch_pos m,
        mul_neg_of_pos_of_neg hp he]
    rw [model,if_neg he] at hd
    exact hb.1 (V.probe_vacuum hx h (hv hd))
  have he : (V.image x).1 < 0 := by
    by_contra! he
    linarith only [hh.2,mul_lt_mul_of_pos_left h (pitch_pos m),pitch_pos m,
      mul_nonneg hp.le he]
  rw [model,if_pos he] at hd
  exact hb.2 (V.probe_solid hx (by linarith only [h]) (hs hd))

end View
end

end PlanarLJ.Cap.Rim
