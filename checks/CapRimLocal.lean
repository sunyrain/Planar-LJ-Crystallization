import CapRimGrid
noncomputable section
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
namespace PlanarLJ.Cap.Rim

def preimageY (Y : Layer) (x : Pt) := scale (1/Y.ε) (plusP x Y.p)

/-- A fixed microscopic neighbourhood agrees in both directions with
one translate of the lattice in the target crystal frame. -/
def Matched (B : Bulk ℝ) (Y : Layer) (m : ℕ) (e u : Pt) :=
  ∃ τ : Pt, (∀ q, d2 q (axes e u) ≤ (8*pitch m)^2 → Lattice B.b (csub q τ) →
      ∃ y ∈ Y.X, d2 (axes e y) q ≤ accuracy m) ∧
    (∀ y ∈ Y.X, d2 y u ≤ (8*pitch m)^2 →
      ∃ q, Lattice B.b (csub q τ) ∧ d2 (axes e y) q ≤ accuracy m)

def EmptyNear (Y : Layer) (m : ℕ) (u : Pt) :=
  ∀ y ∈ Y.X, (8*pitch m)^2 < d2 y u

def WindowsMatch (B : Bulk ℝ) (Y : ℕ → Layer) (Z : ℕ → Pt → Pt)
    (m : ℕ) (e : Pt) (δ : ℝ) :=
  ∀ d : ℝ, 0 < d → ∀ᶠ j in atTop, ∃ M : Set Pt,
    MeasurableSet M ∧ volume M < ⊤ ∧ volume.real M ≤ d ∧
    ∀ᵐ x, x ∉ M →
      (dist (Z j x) origin < δ → EmptyNear (Y j) m (preimageY (Y j) x)) ∧
      (dist (Z j x) (sixth e) < δ → Matched B (Y j) m e (preimageY (Y j) x))


section
variable {e : Pt}

theorem axes_sub (e x y : Pt) : axes e (csub x y) = csub (axes e x) (axes e y) := by
  ext <;> simp only [axes,csub,dot,cross] <;> ring

theorem axes_add (e x y : Pt) : axes e (plusP x y) = plusP (axes e x) (axes e y) := by
  ext <;> simp only [axes,plusP,dot,cross] <;> ring

theorem axes_scale (e : Pt) (r : ℝ) (x : Pt) :
    axes e (scale r x) = scale r (axes e x) := by
  ext <;> simp only [axes,scale,dot,cross] <;> ring

theorem axes_d2 (he : unit e) (x y : Pt) : d2 (axes e x) (axes e y) = d2 x y := by
  simpa only [d2,csub,axes,norm2,dot,sq] using frame he x y

theorem axes_rot (he : unit e) (x : Pt) : axes e (rot e x) = x := by
  unfold unit norm2 dot at he
  ext <;> simp only [axes,rot,dot,cross]
  · linear_combination x.1*he
  · linear_combination x.2*he

theorem rot_axes (he : unit e) (x : Pt) : rot e (axes e x) = x := by
  unfold unit norm2 dot at he
  ext <;> simp only [axes,rot,dot,cross]
  · linear_combination x.1*he
  · linear_combination x.2*he

theorem rot_d2 (he : unit e) (x y : Pt) : d2 (rot e x) (rot e y) = d2 x y := by
  rw [← axes_d2 he,axes_rot he,axes_rot he]

theorem d2_sup (x y : Pt) : dist x y ^ 2 ≤ d2 x y ∧ d2 x y ≤ 2 * dist x y ^ 2 := by
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
  simp only [d2,norm2,dot,csub]
  rcases le_total |x.1-y.1| |x.2-y.2| with h|h
  · have hh := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [max_eq_right h,sq_abs]
    rw [sq_abs,sq_abs] at hh
    constructor <;> nlinarith [sq_nonneg (x.1-y.1)]
  · have hh := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [max_eq_left h,sq_abs]
    rw [sq_abs,sq_abs] at hh
    constructor <;> nlinarith [sq_nonneg (x.2-y.2)]

theorem preimage_point (Y : Layer) (x : Pt) : Y.point (preimageY Y x) = x := by
  have := Y.pos
  ext <;> simp only [preimageY,Layer.point,scale,csub,plusP] <;> field_simp <;> ring

theorem point_preimage (Y : Layer) (x : Pt) : preimageY Y (Y.point x) = x := by
  have := Y.pos
  ext <;> simp only [preimageY,Layer.point,scale,csub,plusP] <;> field_simp <;> ring

end

end PlanarLJ.Cap.Rim
