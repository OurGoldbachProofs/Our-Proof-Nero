import Q484.Signed.CMMarkHExpCoeff
import Q484.Signed.CMMarkHExp

namespace Q484.Signed
open PowerSeries Q484.HeightGrid

theorem cmMarkHExp_coeff {F : Type} [NormedField F] [NumberField F]
    (x : ℕ → F) (b : F) (n : ℕ) :
    cmMarkHExp x b n = (n.factorial : F) * coeff n (hExpSeries (hJetKernel x b)) :=
  cm_mark_hexp_coeff x b (cmMarkHRate x b) (cmMarkHExp x b) rfl (fun _ => rfl)
    (cmMarkHExp_zero x b) (cmMarkHExp_succ x b) n

end Q484.Signed
