import EncPalette
import EncRatCount
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Internal
open scoped FirstOrder

namespace E949.Enc
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]

theorem palette_countable {D : M} {add : M → M → M} (had : DefFn2 M add)
    (spaces : Atlas D add) (small : CardLeM D (omegaM M))
    (wf : WellFounded (L_ZFC.Mem (M := M))) :
    CardLeM (Palette D add had) (omegaM M) :=
  palette_bound had (syntax_countable had spaces small wf)

theorem omegaPalette_countable (F : CompleteOrderedFieldM M)
    (wf : WellFounded (L_ZFC.Mem (M := M))) :
    CardLeM (omegaPalette F) (omegaM M) :=
  palette_countable _ (atlas_spaces F wf ⟨omegaM_isCardinal,subM_refl _⟩)
    (atlas_countable _ _) wf

#print axioms omegaPalette_countable
end E949.Enc
