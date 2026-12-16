import Q484.Compression.LabelSplit
import Q484.Compression.MarkedGrid

noncomputable section
namespace Q484.Compression
open Q484.Smooth
open scoped Classical

variable {σ Λ D τ : Type*} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
  {N : ℕ} [NeZero N] (H : AddSubgroup (τ → ZMod N)) [Fintype H]

def labelEquiv (full : Finset σ) (m J : ℕ) (e : Λ ≃ D × H) (η : Type*) :=
  let f := ((labelSplit full m J e).prodCongr (Equiv.refl η)).trans
    (Equiv.prodAssoc _ _ η)
  let g := ((taylorReindex H full m J).prodCongr (Equiv.refl ((↥full → D) × η))).trans
    (Equiv.prodAssoc _ _ _)
  f.trans g

end Q484.Compression
