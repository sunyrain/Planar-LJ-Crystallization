import SignSpan
open MeasureTheory Filter Topology PlanarLJ.Model PlanarLJ.Box PlanarLJ.Grid PlanarLJ.Localization
open PlanarLJ.Analysis PlanarLJ.Existence PlanarLJ.Extraction PlanarLJ.RealCheck
noncomputable section
namespace PlanarLJ.Spectral
open PlanarLJ.Cap

namespace Interpolation

namespace Span

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 60000000

private theorem s22100 : Span false 17161 22100 :=
  checked 0 8 0 (by decide +kernel)

private theorem s28000 : Span false 22100 28000 :=
  checked 0 9 0 (by decide +kernel)

private theorem s31500 : Span false 28000 31500 :=
  checked 3 10 0 (by decide +kernel)

private theorem s37500 : Span false 31500 37500 :=
  checked 0 9 0 (by decide +kernel)

private theorem s42100 : Span false 37500 42100 :=
  checked 4 9 0 (by decide +kernel)

private theorem s54700 : Span false 42100 54700 :=
  checked 0 12 0 (by decide +kernel)

private theorem s67500 : Span false 54700 67500 :=
  checked 0 9 0 (by decide +kernel)

private theorem s72600 : Span false 67500 72600 :=
  checked 7 7 0 (by decide +kernel)

private theorem s87400 : Span false 72600 87400 :=
  checked 0 9 0 (by decide +kernel)

private theorem s92600 : Span false 87400 92600 :=
  checked 9 7 0 (by decide +kernel)

private theorem s106400 : Span false 92600 106400 :=
  checked 0 8 0 (by decide +kernel)

private theorem s117400 : Span false 106400 117400 :=
  checked 0 8 0 (by decide +kernel)

private theorem s121600 : Span false 117400 121600 :=
  checked 12 7 0 (by decide +kernel)

private theorem s128400 : Span false 121600 128400 :=
  checked 0 7 0 (by decide +kernel)

private theorem s132600 : Span false 128400 132600 :=
  checked 13 7 0 (by decide +kernel)

private theorem s145000 : Span false 132600 145000 :=
  checked 0 8 0 (by decide +kernel)

theorem direct : Span false 17161 145000 :=
  join s22100 <| join s28000 <| join s31500 <| join s37500 <| join s42100 <|
    join s54700 <| join s67500 <| join s72600 <| join s87400 <| join s92600 <|
    join s106400 <| join s117400 <| join s121600 <| join s128400 <| join s132600 s145000

end Span

end Interpolation

end PlanarLJ.Spectral
