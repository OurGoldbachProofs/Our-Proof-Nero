import EncAtlasSpaces
import EncClosureSize

open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Internal
open scoped FirstOrder

namespace E949.Enc
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]

/-- The palette forgets the ambient space of each generated spectrum. -/
noncomputable def Palette (D : M) (add : M → M → M) (had : DefFn2 M add) : M :=
  imageM (sepM (syntaxUniverse D) (least_def (syntaxUniverse D) (syntaxStep_def add had))) defFn1_sndM

theorem mem_Palette {D S : M} {add : M → M → M} {had : DefFn2 M add} :
    S ∈ₘ Palette D add had ↔ ∃ U : M, U ∈ₘ D ∧ GeneratedM add had D U S := by
  rw [Palette,mem_imageM]
  constructor
  · rintro ⟨p,hp,rfl⟩
    obtain ⟨hu,hl⟩ := (mem_sepM _).mp hp
    obtain ⟨U,hU,T,_,rfl⟩ := mem_prodM.mp hu
    rw [sndM_opairM]
    exact ⟨U,hU,hl⟩
  · rintro ⟨U,_,h⟩
    exact ⟨opairM U S,(mem_sepM _).mpr ⟨h.1,h⟩,sndM_opairM _ _⟩

theorem palette_bound {D : M} {add : M → M → M} (had : DefFn2 M add)
    (small : CardLeM (sepM (syntaxUniverse D) (least_def (syntaxUniverse D) (syntaxStep_def add had))) (omegaM M)) :
    CardLeM (Palette D add had) (omegaM M) :=
  CHClosure.countable_image defFn1_sndM small

noncomputable def omegaPalette (F : CompleteOrderedFieldM M) :=
  Palette (atlas (omegaM M) (ratSetM F) (rat F 0))
    (vectorAdd (omegaM M) (ratSetM F) (rat F 0) (def_ratAdd F))
    (def_vectorAdd _ _ _ (def_ratAdd F))

theorem mem_omegaPalette {F : CompleteOrderedFieldM M} {S : M} :
    S ∈ₘ omegaPalette F ↔ ∃ U : M, U ∈ₘ atlas (omegaM M) (ratSetM F) (rat F 0) ∧
      GeneratedM (vectorAdd (omegaM M) (ratSetM F) (rat F 0) (def_ratAdd F))
        (def_vectorAdd _ _ _ (def_ratAdd F))
        (atlas (omegaM M) (ratSetM F) (rat F 0)) U S := mem_Palette

#print axioms mem_omegaPalette
#print axioms palette_bound
end E949.Enc
