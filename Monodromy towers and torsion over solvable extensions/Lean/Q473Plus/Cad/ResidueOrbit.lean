import Q473Plus.Cad.ResidueBlock
import Mathlib.FieldTheory.Normal.Basic

namespace Q473Plus.Cad

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [Normal K L]

theorem residue_extension (E : IntermediateField K L) (f : E →ₐ[K] L) :
    ∃ g : L ≃ₐ[K] L, ∀ x : E, g x.val = f x := by
  refine ⟨AlgEquiv.ofBijective (f.liftNormal L)
    (AlgHom.normal_bijective K L L _), fun x => ?_⟩
  exact f.liftNormal_commutes L x

theorem residue_transitive (E : IntermediateField K L) (u v : E →ₐ[K] L) :
    ∃ g : L ≃ₐ[K] L, g.toAlgHom.comp u = v := by
  obtain ⟨a,ha⟩ := residue_extension E u
  obtain ⟨b,hb⟩ := residue_extension E v
  refine ⟨a.symm.trans b, ?_⟩
  apply AlgHom.ext
  intro x
  change b (a.symm (u x)) = v x
  rw [← ha, a.symm_apply_apply, hb]

omit [Normal K L] in
theorem residue_stabilizer (E : IntermediateField K L) (g : L ≃ₐ[K] L) :
    g.toAlgHom.comp E.val = E.val ↔ ∀ x : E, g x.val = x.val := by
  constructor
  · exact fun h x => DFunLike.congr_fun h x
  · exact fun h => AlgHom.ext h

end Q473Plus.Cad
