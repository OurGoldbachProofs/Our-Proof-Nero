import Q484.Tensor.CenterLimit
import Q484.Tensor.ArchDense
import Q484.Tensor.DiscFinite

namespace Q484.Tensor
open Q484.Readout Q484.Criterion

theorem centered_iff_disc (F : Type) [Field F] [NumberField F] :
    CenteredDiscCover F ↔ DiscCover F :=
  ⟨CenteredDiscCover.discCover, fun cover =>
    centered_of_dense cover arch_dense discFinite⟩

end Q484.Tensor
