import CapBodySector
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Cap.Body
open Smooth

variable {B : Bulk ℝ} {S : Surface ℝ} {K : Set Pt} {u v : Pt}

theorem sector_area (hb : B.correct) (hs : S.correct B Real.sqrt) :
    volume.real ({x | wulff S.c x} ∩ sector) = S.A / 6 := by
  rw [(symmetric_wulff hb hs.1).sector_area (compact_wulff S.c).measure_lt_top.ne,area hs]

theorem rot_sector_area (hb : B.correct) (hs : S.correct B Real.sqrt) (hu : unit u) :
    volume.real ((rot u '' {x | wulff S.c x}) ∩ sector) = S.A / 6 := by
  have hk := (compact_wulff S.c).image (rot_continuous u)
  rw [((symmetric_wulff hb hs.1).rotated hu).sector_area hk.measure_lt_top.ne,
    rot_area hu,area hs]

/-- The sector can be fixed in a frame unrelated to that of the body. -/
theorem Symmetric.cut_area (h : Symmetric K) (hk : IsCompact K) (hv : unit v) :
    volume.real (K ∩ (rot v '' sector)) = volume.real K / 6 := by
  let w : Pt := (v.1,-v.2)
  have hw : unit w := by simpa [w,unit,norm2,dot] using hv
  have he : rot w = Rim.axes v := by
    funext x
    ext <;> simp [Rim.axes,w,rot,dot,cross] <;> ring
  have hi : Function.Injective (rot w) := (show Function.LeftInverse (Rim.axes w) (rot w)
    from Rim.axes_rot hw).injective
  have hh : rot w '' (rot v '' sector) = sector := by
    rw [Set.image_image,he]
    simp only [Rim.axes_rot hv,Set.image_id']
  rw [← rot_area hw (K ∩ (rot v '' sector)),Set.image_inter hi,hh,
    (h.rotated hw).sector_area (hk.image (rot_continuous w)).measure_lt_top.ne,rot_area hw]

theorem cut_area (hb : B.correct) (hs : S.correct B Real.sqrt)
    (hu : unit u) (hv : unit v) :
    volume.real ((rot u '' {x | wulff S.c x}) ∩ (rot v '' sector)) = S.A / 6 := by
  rw [((symmetric_wulff hb hs.1).rotated hu).cut_area
    ((compact_wulff S.c).image (rot_continuous u)) hv,rot_area hu,area hs]

/-- A dilated copy of a single angular piece, including translations. -/
theorem move_sector (hb : B.correct) (hs : S.correct B Real.sqrt)
    (hu : unit u) (a : ℝ) (p : Pt) :
    volume.real ((fun x => scale a (rot u x)+p) '' ({x | wulff S.c x} ∩ sector)) =
      a^2*S.A / 6 := by
  rw [move_area hu,sector_area hb hs]
  ring

end PlanarLJ.Cap.Body
