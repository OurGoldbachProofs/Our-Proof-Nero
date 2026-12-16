import Q473Plus.Effect.GeometricResidue

namespace Q473Plus.Effect.Atlas
open AlgebraicGeometry CategoryTheory
universe u
variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]

theorem generic_evaluation (U : Y.Opens) [Nonempty U] (y : Y) (hy : y ∈ U)
    (eq : y = genericPoint Y) :
    ∃ e : Y.functionField ≃+* Y.residueField y,
      ∀ a : Γ(Y,U), e (algebraMap Γ(Y,U) Y.functionField a) = Y.evaluation U y hy a := by
  subst y
  let r : Y.functionField →+* Y.residueField (genericPoint Y) :=
    (Y.residue (genericPoint Y)).hom
  exact ⟨RingEquiv.ofBijective r ⟨r.injective,Y.residue_surjective _⟩,fun _ => rfl⟩

theorem generic_embedding (f : X ⟶ Y)
    (hpt : f (genericPoint X) = genericPoint Y)
    (hres : Function.Bijective (f.residueFieldMap (genericPoint X)).hom)
    (U : Y.Opens) [hU : Nonempty U] :
    letI := (f.app U).hom.toAlgebra
    ∃ j : Γ(X, f ⁻¹ᵁ U) →ₐ[Γ(Y,U)] Y.functionField, Function.Injective j := by
  letI := (f.app U).hom.toAlgebra
  have hx : f (genericPoint X) ∈ U := by
    rw [hpt]
    exact ((genericPoint_spec Y).mem_open_set_iff U.isOpen).mpr (by simpa using hU)
  have hV : Nonempty (f ⁻¹ᵁ U) := ⟨⟨genericPoint X,hx⟩⟩
  obtain ⟨e,he⟩ := generic_evaluation U _ hx hpt
  obtain ⟨d,hd⟩ := generic_evaluation (f ⁻¹ᵁ U) (genericPoint X) hx rfl
  let r := RingEquiv.ofBijective _ hres
  let t := e.trans r
  let j := t.symm.toRingHom.comp (d.toRingHom.comp
    (algebraMap Γ(X,f ⁻¹ᵁ U) X.functionField))
  have comm (a : Γ(Y,U)) :
      j (algebraMap Γ(Y,U) Γ(X,f ⁻¹ᵁ U) a) = algebraMap Γ(Y,U) Y.functionField a := by
    apply t.injective
    change t (t.symm (d (algebraMap Γ(X,f ⁻¹ᵁ U) X.functionField (f.app U a)))) =
      r (e (algebraMap Γ(Y,U) Y.functionField a))
    rw [RingEquiv.apply_symm_apply,hd,he]
    exact (Scheme.evaluation_naturality_apply f _ hx a).symm
  refine ⟨{ j with commutes' := comm },?_⟩
  exact t.symm.injective.comp (d.injective.comp (X.germToFunctionField_injective _))

end Q473Plus.Effect.Atlas
