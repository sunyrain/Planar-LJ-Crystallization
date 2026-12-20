import CapPolarTile
import CapPushDensity
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Count
open Push Real Classical
namespace Polar

variable {Z : Layer} {M : Mesh} {a : Pt} {t : Triple}

def normal (u : ℂ) := xy (Riesz.direction u)

theorem normal_unit (u : ℂ) : unit (normal u) := by
  change norm2 (xy (Riesz.direction u)) = 1
  rw [norm_xy,Riesz.direction_unit,one_pow]

theorem project_eq (a b c : Pt) (u : ℂ) :
    ‖u‖ * (project a (normal u) b - project a (normal u) c) =
      testPair u (Push.asComplex b - Push.asComplex c) := by
  conv_rhs => rw [← Riesz.direction_scale u]
  simp only [project,normal,xy,dot,csub,testPair,Push.asComplex,Complex.sub_re,Complex.sub_im,
    Complex.real_smul,Complex.re_ofReal_mul,Complex.im_ofReal_mul]
  ring

def share (u : ℂ) (a : Pt) (t : Triple) :=
  ‖u‖ * gain (slope a (project a (normal u))) t

theorem sum_share (F : Pt → ℂ) (ht : t ∈ triples Z.X) :
    (∑ a ∈ Z.X.toFinset, share (F (Z.point a)) a t) = 2*endFlux Z F t := by
  obtain ⟨⟨ha,hb,hc,_⟩,_⟩ := mem_triples.mp ht
  simp only [share,gain,triangle,Tile.sectors,vsum,List.foldr_cons,List.foldr_nil,
    slope,add_zero,mul_add,mul_ite,mul_zero,Finset.sum_add_distrib,Finset.sum_ite_eq',
    List.mem_toFinset,if_pos ha,if_pos hb,if_pos hc,project_eq,endFlux]
  ring

theorem site_share (hm : M.Valid Z.X) (hp : M.Pointed Z.X) (hs : Loose Z.X)
    (ha : a ∈ Z.X) (u : ℂ) :
    (∑ t ∈ triples Z.X, share u a t) ≤ 2 * 1.02 * (if ¬Complete Z.X a then ‖u‖ else 0) := by
  unfold share
  rw [← Finset.mul_sum]
  apply (mul_le_mul_of_nonneg_left (local_bound hm hp hs Z.sep.1 ha (normal_unit u))
    (norm_nonneg _)).trans
  by_cases hc : Complete Z.X a <;> simp [hc,mul_comm]

end Polar

/-- A directional defect estimate at every finite scale. No bound on
the number of good components in a star is needed. -/
theorem polar {Z : Layer} {M : Mesh} (hm : M.Valid Z.X) (hp : M.Pointed Z.X)
    (hs : Loose Z.X) : Flux Z := by
  intro F
  have h₀ := Finset.sum_le_sum (s := Z.X.toFinset) (fun a ha =>
    Polar.site_share hm hp hs (List.mem_toFinset.mp ha) (F (Z.point a)))
  rw [Finset.sum_comm,← Finset.mul_sum,← Finset.sum_filter] at h₀
  have h₁ := Finset.sum_congr rfl (s₁ := triples Z.X) (fun _ ht => Polar.sum_share F ht)
  rw [h₁,← Finset.mul_sum] at h₀
  unfold count bad
  linarith only [mul_le_mul_of_nonneg_left h₀ Z.pos.le]

end PlanarLJ.Cap.Count
