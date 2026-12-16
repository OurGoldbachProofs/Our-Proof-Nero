import Q484.Tensor.SliceStream
import Q484.Tensor.SliceReal

namespace Q484.Quant
open Q484.Tensor Q484.Smooth Q484.Criterion Q484.Spectral
variable {H m N s : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
noncomputable def stationRead (coord : (sliceWords m s × sliceEndpoint H m N s) →
    sliceEndpoint H m N s → E →L[ℂ] ℂ)
    (u : Fin 3 → Fin (m*s) → Fin 2) (v : Fin 2 → Fin (Fintype.card (sliceData H m N s))) :
    E →L[ℂ] ℂ :=
  let y := sliceCoords H m N s (u,v)
  coord (y.1,y.2.1) y.2.2

end Q484.Quant

