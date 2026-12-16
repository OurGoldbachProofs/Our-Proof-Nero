import Q473Plus.CompactGenerators
namespace Q473Plus
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
variable {p g d : ℕ} [Fact p.Prime]

local notation "Ambient" => Matrix.GeneralLinearGroup (FourPairs (Fin (2*g))) ℤ_[p]

theorem integralTypes_of_specializations (analytic : GeometricUniformisation)
    (dual : ∀ i : Member g d, Gal i.K →* Matrix.GeneralLinearGroup (Fin (2*g)) ℤ_[p])
    (S : Set (Subgroup Ambient)) (fin : S.Finite)
    (fibres : ∀ i, ∃ H ∈ S, ∃ (K : Type) (_ : Field K) (_ : NumberField K)
        (E : IntermediateField K (AlgebraicClosure K)) (_ : FiniteDimensional K E),
        Module.finrank K E ≤ d ∧
        ∃ ρ : (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) →* H,
        Function.Surjective ρ ∧ Continuous ρ ∧ ∃ a : Ambient,
          ((MulAut.conj a).toMonoidHom.comp (zarhinRep analytic i (dual i))).range =
          E.fixingSubgroup.map (H.subtype.comp ρ)) :
    IntegralTypes g d p := by

  let R := {H ∈ S | CompactSpace H}
  apply integralTypes_of_fibres analytic dual R (fin.subset fun _ h => h.1)
  · intro H hH
    letI : CompactSpace H := hH.2
    exact compact_generators H
  intro i
  obtain ⟨H,hH,K,field,nf,E,fd,deg,ρ,sur,cont,a,eq⟩ := fibres i
  exact ⟨H,⟨hH,sur.compactSpace cont⟩,K,field,nf,E,fd,deg,ρ,sur,cont,a,eq⟩
end Q473Plus
