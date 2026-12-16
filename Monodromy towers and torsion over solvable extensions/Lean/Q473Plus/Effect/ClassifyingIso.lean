import Q473Plus.Effect.GenericEmbedding
import Q473Plus.Effect.TrivialNormalization

namespace Q473Plus.Effect.Atlas
open AlgebraicGeometry CategoryTheory
universe u
variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]

theorem classifying_isomorphism (f : X ⟶ Y)
    [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
    [CharZero (Y.residueField (f (genericPoint X)))]
    (normal : ∀ U : Y.Opens, IsAffineOpen U → Nonempty U → IsIntegrallyClosed Γ(Y,U))
    (bij : ∀ (K : Type u) [Field K] [IsAlgClosed K],
      Function.Bijective (fun g : Spec (.of K) ⟶ X => g ≫ f)) : IsIso f := by
  obtain ⟨pt,res⟩ := geometric_generic f bij
  exact geometric_iso f bij (fun _ _ => trivial_normalization f normal
    (fun U _ _ => generic_embedding f pt res U))

end Q473Plus.Effect.Atlas
