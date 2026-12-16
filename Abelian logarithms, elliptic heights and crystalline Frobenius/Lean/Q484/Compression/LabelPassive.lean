import Q484.Compression.LabelEquiv
import Q484.Compression.PassiveReindex

namespace Q484.Compression
open Q484.Smooth
open scoped Kronecker Classical

variable {σ Λ D τ η : Type*} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
  {N : ℕ} [NeZero N] (H : AddSubgroup (τ → ZMod N)) [Fintype H]
  [DecidableEq Λ] [DecidableEq D] [DecidableEq H]

theorem label_passive (full : Finset σ) (m J : ℕ) (e : Λ ≃ D × H)
    (Z : Matrix η η ℂ) :
    let X := RetainedBox full m J × (↥full → Λ)
    let Y := ↥full → H × Fin m
    let P := JetIndex (fullᶜ).card J
    let C := ↥full → D
    let f := labelEquiv H full m J e η
    ((1 : Matrix X X ℂ) ⊗ₖ Z).submatrix f.symm f.symm =
      (1 : Matrix Y Y ℂ) ⊗ₖ ((1 : Matrix P P ℂ) ⊗ₖ ((1 : Matrix C C ℂ) ⊗ₖ Z)) := by
  intro X Y P C f
  let g := ((taylorReindex H full m J).prodCongr (Equiv.refl (C × η))).trans
    (Equiv.prodAssoc _ _ _)
  have h := passive_reindex (labelSplit full m J e) Z
  exact (congrArg (fun M => Matrix.submatrix M g.symm g.symm) h).trans
    (passive_reindex (taylorReindex H full m J) ((1 : Matrix C C ℂ) ⊗ₖ Z))

end Q484.Compression
