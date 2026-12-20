import CapBodyBase
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Body
open Smooth

variable {B : Bulk ℝ} {S : Surface ℝ} {c : Pt → ℝ} {u : Pt} {K : Set Pt}

/-- The linear rotation on the real plane, with the same multiplication
convention as the lattice labels. -/
def rotation (u : Pt) : Pt →ₗ[ℝ] Pt :=
  Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ)
    !![u.1,-u.2;u.2,u.1]

theorem rotation_apply (u x : Pt) : rotation u x = rot u x := by
  rw [rotation,Matrix.toLin_finTwoProd_apply]
  simp [rot,sub_eq_add_neg]

theorem rotation_det (u : Pt) : LinearMap.det (rotation u) = norm2 u := by
  rw [rotation,LinearMap.det_toLin,Matrix.det_fin_two_of]
  unfold norm2 dot
  ring

theorem rot_continuous (u : Pt) : Continuous (rot u) := by
  unfold rot
  fun_prop

theorem rot_preimage (hu : unit u) (K : Set Pt) : volume (rot u ⁻¹' K) = volume K := by
  have hd : LinearMap.det (rotation u) = 1 := (rotation_det _).trans hu
  rw [show rot u = ⇑(rotation u) from funext (fun x => (rotation_apply u x).symm),
    Measure.addHaar_preimage_linearMap volume (hd.trans_ne one_ne_zero),hd]
  simp

theorem rot_preserving (hu : unit u) : MeasurePreserving (rot u) volume volume := by
  have hm := (rot_continuous u).measurable
  refine ⟨hm,?_⟩
  ext K hK
  rw [Measure.map_apply hm hK,rot_preimage hu]

/-- The area identity holds for all sets, and includes the zero
dilation as well as negative dilation parameters. -/
theorem scale_rot_area (hu : unit u) (a : ℝ) (K : Set Pt) :
    volume.real ((fun x => scale a (rot u x)) '' K) = a^2 * volume.real K := by
  have hr : Module.finrank ℝ Pt = 2 := by simp [Pt,Module.finrank_prod]
  have he : (fun x => scale a (rot u x)) = ⇑(a • rotation u) := by
    funext x
    rw [LinearMap.smul_apply,rotation_apply]
    rfl
  rw [he,measureReal_def,Measure.addHaar_image_linearMap,LinearMap.det_smul,
    rotation_det,show norm2 u = 1 from hu,hr,mul_one,abs_of_nonneg (sq_nonneg _),
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (sq_nonneg _),measureReal_def]

theorem rot_area (hu : unit u) (K : Set Pt) : volume.real (rot u '' K) = volume.real K := by
  simpa [scale] using scale_rot_area hu 1 K

theorem move_area (hu : unit u) (a : ℝ) (p : Pt) (K : Set Pt) :
    volume.real ((fun x => scale a (rot u x)+p) '' K) = a^2 * volume.real K := by
  rw [show (fun x => scale a (rot u x)+p) = (fun x => x+p) ∘
      (fun x => scale a (rot u x)) from rfl,Set.image_comp,Set.image_add_right,
    measureReal_def,measure_preimage_add_right]
  exact scale_rot_area hu a K

theorem move_wulff (hs : S.correct B Real.sqrt) (hu : unit u) (a : ℝ) (p : Pt) :
    volume.real ((fun x => scale a (rot u x)+p) '' {x | wulff S.c x}) = a^2*S.A := by
  rw [move_area hu,area hs]

def Symmetric (K : Set Pt) := ∀ x : Pt, spin (Real.sqrt 3 / 2) x ∈ K ↔ x ∈ K

theorem symmetric_wulff (hb : B.correct) (hc : CellLaw B Real.sqrt c) :
    Symmetric {x | wulff c x} := symmetry hb hc

theorem spin_rot (u x : Pt) :
    spin (Real.sqrt 3 / 2) (rot u x) = rot u (spin (Real.sqrt 3 / 2) x) := by
  ext <;> simp only [spin,rot] <;> ring

theorem Symmetric.rotated (hs : Symmetric K) (hu : unit u) : Symmetric (rot u '' K) := by
  intro x
  obtain ⟨y,rfl⟩ : ∃ y, rot u y = x := ⟨Rim.axes u x,Rim.rot_axes hu x⟩
  have hi : Function.Injective (rot u) := (show Function.LeftInverse (Rim.axes u) (rot u)
    from Rim.axes_rot hu).injective
  simp only [spin_rot,Set.mem_image,hi.eq_iff,exists_eq_right]
  exact hs y

end PlanarLJ.Cap.Body
