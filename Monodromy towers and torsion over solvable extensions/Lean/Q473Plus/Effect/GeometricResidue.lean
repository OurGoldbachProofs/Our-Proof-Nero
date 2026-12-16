import Q473Plus.Effect.GeometricIso

namespace Q473Plus.Effect.Atlas
open AlgebraicGeometry CategoryTheory
universe u
variable {X Y : Scheme.{u}}

theorem purely_inseparable_bijective {K L : Type*} [Field K] [Field L] [CharZero K]
    (f : K →+* L) (h : f.IsPurelyInseparable) : Function.Bijective f := by
  let : Algebra K L := f.toAlgebra
  have : IsPurelyInseparable K L := h
  exact IsPurelyInseparable.bijective_algebraMap_of_isSeparable K L

theorem geometric_residue (f : X ⟶ Y) [UniversallyInjective f] (x : X)
    [CharZero (Y.residueField (f x))] : Function.Bijective (f.residueFieldMap x).hom := by
  have h := ((tfae_universallyInjective f).out 1 3).mp
    (inferInstance : UniversallyInjective f)
  exact purely_inseparable_bijective _ (h.2 x)

theorem geometric_generic (f : X ⟶ Y) [IrreducibleSpace X] [IrreducibleSpace Y]
    (bij : ∀ (K : Type u) [Field K] [IsAlgClosed K],
      Function.Bijective (fun g : Spec (.of K) ⟶ X => g ≫ f))
    [CharZero (Y.residueField (f (genericPoint X)))] :
    f (genericPoint X) = genericPoint Y ∧
    Function.Bijective (f.residueFieldMap (genericPoint X)).hom := by
  have hs := geometric_surjective f (fun K _ _ => (bij K).2)
  have hi := geometric_radicial f (fun K _ _ => (bij K).1)
  refine ⟨?_,geometric_residue f _⟩
  apply ((genericPoint_spec Y).eq _).symm
  have h := (genericPoint_spec X).image f.continuous
  rw [Set.image_univ,Set.range_eq_univ.mpr f.surjective,closure_univ] at h
  exact h

end Q473Plus.Effect.Atlas

