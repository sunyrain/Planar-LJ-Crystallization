import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/- Finite scalar parts of the localization and seam estimates.
   Angles in this file are divided by π. The geometric incidence data,
   estimates on the flux, and passage to measures are analytic inputs.
   The original equal split and the stronger split are both checked. -/
namespace PlanarLJ.LocalEnergy
noncomputable section

def D : ℝ := 89/200
def vertex (a u v : ℝ) := 3*D*a/2 + (u-D)/4 + (v-D)/4
def rim (a u v : ℝ) := D*(3-3*a/2) + (u-D)/4 + (v-D)/4

-- The triangle, two endpoints of a single active edge, and a singleton.
theorem triangle_mass {a b c : ℝ} (h : a+b+c = 1) (u v w : ℝ) :
    vertex a u v + vertex b v w + vertex c w u = (u+v+w)/2 := by
  unfold vertex D
  linarith

theorem pair_mass {a b c : ℝ} (h : a+b+c = 1) (u : ℝ) :
    vertex a u D + vertex b u D = D*(1-3*c/2)+u/2 := by
  unfold vertex D
  linarith

theorem singleton_mass (a : ℝ) : vertex a D D = 3*D*a/2 := by
  unfold vertex
  ring

-- With opposite side x and the two others y,z, c is the cosine.
theorem smallest_angle {x y z c : ℝ} (hy : 0 < y) (hz : 0 < z)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hxz : x ≤ z)
    (law : 2*y*z*c = y^2+z^2-x^2) : 1/2 ≤ c := by
  have h1 : x*x ≤ y*z := mul_le_mul hxy hxz hx hy.le
  have h2 : y*z ≤ 2*y*z*c := by nlinarith [sq_nonneg (y-z)]
  apply le_of_mul_le_mul_left _ (show 0 < 2*y*z by positivity)
  linarith

structure Price (C B : ℝ) : Prop where
  pos : 0 < C
  cap : B ≤ C*D

theorem prices : Price 3 (107/100) ∧ Price (26/9) (2571/2500) := by
  constructor <;> constructor <;> norm_num [D]

variable {C B : ℝ}

theorem triangle_flux {w j : ℝ} (h : j ≤ C*w) :
    j ≤ 2*C*(w/2) := by linarith

theorem bad_share {w : ℝ} (h : 3/250 ≤ w) : 1/500 ≤ (w/2)/3 := by
  linarith

-- A connected face pays one share at each endpoint, two opposite.
def gamma : ℝ := 9 * (1/50:ℝ)^2 / (51/50:ℝ)^8
def share (u v w : ℝ) := (u+v+2*w)/8

theorem mass_split (u v w : ℝ) :
    share u v w + share v w u + share w u v = (u+v+w)/2 := by
  unfold share
  ring

theorem constants :
    1/326 < gamma ∧ gamma < 1/325 ∧ gamma ≤ D/8 ∧
      4*gamma ≤ 32*(1/50:ℝ)^2/(49/50:ℝ)^8 := by
  norm_num [D, gamma]

-- No monotonicity oracle: use difference of fourth powers above 1.02.
theorem upper_band {r : ℝ} (ha : 51/50 ≤ r) (hb : r ≤ 131/100) :
    4*gamma ≤ 36*(r-1)^2/r^8 := by
  have hr : 0 < r := by linarith
  have h1 : r^2 ≤ (131/100:ℝ)^2 := by nlinarith
  have h2 : (r+51/50)*(r^2+(51/50)^2) ≤ 8 := by
    nlinarith [mul_nonneg (show 0 ≤ 131/100-r by linarith)
      (show 0 ≤ r^2+(51/50)^2 by positivity)]
  have h3 : r^4 - (51/50)^4 ≤ 8*(r-51/50) := by
    nlinarith only [mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr ha)]
  have h4 : (1/50:ℝ)*r^4 ≤ (r-1)*(51/50)^4 := by linarith
  have h5 := pow_le_pow_left₀ (by positivity) h4 2
  rw [mul_pow,mul_pow,← pow_mul,← pow_mul] at h5
  unfold gamma
  rw [← mul_div_assoc,div_le_div_iff₀ (by norm_num) (by positivity)]
  linarith only [h5]

theorem lower_band {r : ℝ} (hr : 0 < r) (ha : r ≤ 49/50) :
    4*gamma ≤ 32*(r-1)^2/r^8 := by
  refine constants.2.2.2.trans (div_le_div₀ (by positivity) ?_ (by positivity) ?_)
  · nlinarith [sq_nonneg (r-49/50)]
  · exact pow_le_pow_left₀ hr.le ha 8

theorem opposite_share {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hw : 4*gamma ≤ w) : gamma ≤ share u v w := by
  unfold share
  linarith

theorem adjacent_shares {u v w x y : ℝ} (hu : 4*gamma ≤ u)
    (hv : 0 ≤ v) (hw : 0 ≤ w) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    gamma ≤ share u v w + share u x y := by
  unfold share
  linarith

theorem long_share {v w : ℝ} (hv : 0 ≤ v) (hw : 0 ≤ w) :
    gamma ≤ share D v w := by
  unfold share
  linarith [constants.2.2.1]

theorem transport_flux {j m a : ℝ} (hj : j ≤ 2*C*m) (hm : 0 < m) (ha : 0 ≤ a) :
    (a/m)*j ≤ 2*C*a := by
  calc
    _ ≤ (a/m)*(2*C*m) := mul_le_mul_of_nonneg_left hj (div_nonneg ha hm.le)
    _ = _ := by field_simp

theorem improved_interpolation {m d b : ℝ} (hd : 9*d/52 ≤ m) (hb : gamma*b ≤ m) :
    d/6 + gamma*b/27 ≤ m := by linarith

theorem pair_budget (p : Price C B) {a w j : ℝ}
    (ha : a ≤ 1/3) (hw : 0 ≤ w) (hj : j ≤ B+C*w) :
    gamma ≤ (D*(1-3*a/2)+w/2)/2 ∧ j ≤ 2*C*(D*(1-3*a/2)+w/2) := by
  have h : D/2+w/2 ≤ D*(1-3*a/2)+w/2 := by unfold D; linarith
  refine ⟨by linarith [constants.2.2.1, show 0 < D by norm_num [D]], ?_⟩
  linarith only [hj,p.cap,mul_le_mul_of_nonneg_left h p.pos.le]

-- Each incident hull edge contributes half of its flux at the vertex.
theorem hull_budget (p : Price C B) {a u v i j : ℝ}
    (ha : a ≤ 1) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hi : i ≤ B+C*u) (hj : j ≤ B+C*v) :
    gamma ≤ rim a u v ∧ (i+j)/2 ≤ 2*C*rim a u v := by
  have h : D+(u+v)/4 ≤ rim a u v := by unfold rim D; linarith
  refine ⟨by linarith [constants.2.2.1, show 0 < D by norm_num [D]], ?_⟩
  linarith only [hi,hj,p.cap,mul_le_mul_of_nonneg_left h p.pos.le,
    mul_pos p.pos (show 0 < D by norm_num [D])]

theorem interpolate {m d b : ℝ} (hd : 9*d/52 ≤ m) (hb : b/500 ≤ m) :
    d/6 + b/13500 ≤ m := by linarith

-- Summing a full star with only short spokes counts each incident
-- weight twice, so spokes and opposite edges have the same coefficient.
theorem cyclic_share {ι : Type*} [Fintype ι] (q : ι ≃ ι) (u w : ι → ℝ) :
    (∑ i, share (u i) (u (q i)) (w i)) = (∑ i, (u i + w i))/4 := by
  unfold share
  simp only [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum,
    Equiv.sum_comp q u]
  ring

-- At a transition between a short and a long spoke a connected face
-- pays D/8 or more. A disconnected face pays at least D/4.
theorem transition {u a : ℝ} (hu : 0 ≤ u) (ha : a ≤ 1/3) :
    gamma ≤ (D*(1-3*a/2)+u/2)/2 := by
  have h := constants.2.2.1
  unfold D at h ⊢
  linarith

-- Replacing all points in a disk with a distant competitor of the
-- same count, with a possible nonnegative global energy gap.
theorem disk_comparison {inner outer cross trial gap err : ℝ}
    (h : inner + outer + cross ≤ outer + trial + gap)
    (hc : -err ≤ cross) : inner ≤ trial + err + gap := by
  linarith

-- A linear functional on a lattice coset admits a nonpositive choice
-- with each basis coordinate in [-1,1]. The functional is fixed first.
theorem coordinate (x a : ℝ) :
    ∃ n : ℤ, -1 ≤ x-n ∧ x-n ≤ 1 ∧ a*(x-n) ≤ 0 := by
  have h := Int.floor_le x
  have k := Int.lt_floor_add_one x
  by_cases ha : a ≤ 0
  · exact ⟨⌊x⌋, by linarith, by linarith, mul_nonpos_of_nonpos_of_nonneg ha (by linarith)⟩
  · refine ⟨⌊x⌋+1, ?_⟩
    push_cast
    exact ⟨by linarith, by linarith, mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)⟩

theorem lift_choice (x y a b : ℝ) :
    ∃ m n : ℤ, -1 ≤ x-m ∧ x-m ≤ 1 ∧ -1 ≤ y-n ∧ y-n ≤ 1 ∧
      a*(x-m)+b*(y-n) ≤ 0 := by
  obtain ⟨m,hm,hM,hx⟩ := coordinate x a
  obtain ⟨n,hn,hN,hy⟩ := coordinate y b
  exact ⟨m,n,hm,hM,hn,hN,by linarith⟩


-- Here x and y are squared lengths, d is a squared distance,
-- and p is the scalar product of the two neighbor vectors.
theorem exposed_neighbor {x y d p : ℝ}
    (hx : (98/100 : ℝ)^2 ≤ x) (hy : y ≤ (102/100 : ℝ)^2)
    (hd : (855/1000 : ℝ)^2 ≤ d) (law : 2*p = x+y-d) : p < x := by
  linarith

-- q is the cyclic successor. The variation bound is supplied by
-- convexity of the ordered polygon of neighbor vectors.
theorem alternating_projection {ι : Type*} [Fintype ι] (q : ι ≃ ι)
    (a s : ι → ℝ) (ha : ∀ i, s (q i) = -s i) (hs : ∀ i, |s i| = 1)
    (ht : ∑ i, |a i - a (q i)| ≤ 4*(102/100 : ℝ)) :
    |(∑ i, s i * a i)/2| ≤ 102/100 := by
  have he : (∑ i, s i * (a i - a (q i))) = 2 * ∑ i, s i * a i := by
    have hq := Equiv.sum_comp q (fun i => s i * a i)
    simp only [ha, neg_mul, Finset.sum_neg_distrib] at hq
    simp only [mul_sub, Finset.sum_sub_distrib]
    linarith
  have hb := Finset.abs_sum_le_sum_abs (fun i => s i * (a i - a (q i))) Finset.univ
  rw [he, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)] at hb
  simp only [abs_mul, hs, one_mul] at hb
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith

end
end PlanarLJ.LocalEnergy

#print axioms PlanarLJ.LocalEnergy.triangle_mass
#print axioms PlanarLJ.LocalEnergy.pair_mass
#print axioms PlanarLJ.LocalEnergy.singleton_mass
#print axioms PlanarLJ.LocalEnergy.smallest_angle
#print axioms PlanarLJ.LocalEnergy.prices
#print axioms PlanarLJ.LocalEnergy.triangle_flux
#print axioms PlanarLJ.LocalEnergy.bad_share
#print axioms PlanarLJ.LocalEnergy.pair_budget
#print axioms PlanarLJ.LocalEnergy.hull_budget
#print axioms PlanarLJ.LocalEnergy.interpolate
#print axioms PlanarLJ.LocalEnergy.coordinate
#print axioms PlanarLJ.LocalEnergy.lift_choice
#print axioms PlanarLJ.LocalEnergy.exposed_neighbor
#print axioms PlanarLJ.LocalEnergy.alternating_projection
#print axioms PlanarLJ.LocalEnergy.mass_split
#print axioms PlanarLJ.LocalEnergy.constants
#print axioms PlanarLJ.LocalEnergy.upper_band
#print axioms PlanarLJ.LocalEnergy.lower_band
#print axioms PlanarLJ.LocalEnergy.opposite_share
#print axioms PlanarLJ.LocalEnergy.adjacent_shares
#print axioms PlanarLJ.LocalEnergy.long_share
#print axioms PlanarLJ.LocalEnergy.transport_flux
#print axioms PlanarLJ.LocalEnergy.improved_interpolation
#print axioms PlanarLJ.LocalEnergy.cyclic_share
#print axioms PlanarLJ.LocalEnergy.transition
#print axioms PlanarLJ.LocalEnergy.disk_comparison
