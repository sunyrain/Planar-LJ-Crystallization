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

private theorem s900 : Span true 200 900 :=
  checked 0 5 112 (by decide +kernel)

private theorem s2200 : Span true 900 2200 :=
  checked 0 6 64 (by decide +kernel)

private theorem s5200 : Span true 2200 5200 :=
  checked 0 7 48 (by decide +kernel)

private theorem s8400 : Span true 5200 8400 :=
  checked 0 8 40 (by decide +kernel)

private theorem s11600 : Span true 8400 11600 :=
  checked 1 9 32 (by decide +kernel)

private theorem s18500 : Span true 11600 18500 :=
  checked 0 10 28 (by decide +kernel)

private theorem s28000 : Span true 18500 28000 :=
  checked 0 12 24 (by decide +kernel)

private theorem s31500 : Span true 28000 31500 :=
  checked 3 10 24 (by decide +kernel)

private theorem s38000 : Span true 31500 38000 :=
  checked 0 9 24 (by decide +kernel)

private theorem s42100 : Span true 38000 42100 :=
  checked 4 9 24 (by decide +kernel)

private theorem s54700 : Span true 42100 54700 :=
  checked 0 12 24 (by decide +kernel)

private theorem s67500 : Span true 54700 67500 :=
  checked 0 9 24 (by decide +kernel)

private theorem s72600 : Span true 67500 72600 :=
  checked 7 7 24 (by decide +kernel)

private theorem s87400 : Span true 72600 87400 :=
  checked 0 9 24 (by decide +kernel)

private theorem s92600 : Span true 87400 92600 :=
  checked 9 7 24 (by decide +kernel)

private theorem s106400 : Span true 92600 106400 :=
  checked 0 8 24 (by decide +kernel)

private theorem s117400 : Span true 106400 117400 :=
  checked 0 8 24 (by decide +kernel)

private theorem s121600 : Span true 117400 121600 :=
  checked 12 7 24 (by decide +kernel)

private theorem s128400 : Span true 121600 128400 :=
  checked 0 7 24 (by decide +kernel)

private theorem s132600 : Span true 128400 132600 :=
  checked 13 7 24 (by decide +kernel)

private theorem s145000 : Span true 132600 145000 :=
  checked 0 8 24 (by decide +kernel)

theorem fourier : Span true 200 145000 :=
  join s900 <| join s2200 <| join s5200 <| join s8400 <| join s11600 <|
    join s18500 <| join s28000 <| join s31500 <| join s38000 <| join s42100 <|
    join s54700 <| join s67500 <| join s72600 <| join s87400 <| join s92600 <|
    join s106400 <| join s117400 <| join s121600 <| join s128400 <| join s132600 s145000

end Span

end Interpolation

end PlanarLJ.Spectral
