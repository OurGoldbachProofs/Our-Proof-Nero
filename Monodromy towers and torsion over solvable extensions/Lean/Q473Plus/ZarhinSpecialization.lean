import Q473Plus.ZarhinImage
import Q473Plus.SpecializedImages
namespace Q473Plus
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
variable {p g d : ℕ} [Fact p.Prime]

abbrev FourPairs (N : Type) := N ⊕ (N ⊕ ((N ⊕ N) ⊕ ((N ⊕ N) ⊕ (N ⊕ N))))
local notation "Ambient" => Matrix.GeneralLinearGroup (FourPairs (Fin (2*g))) ℤ_[p]

theorem integralTypes_of_fibres (analytic : GeometricUniformisation)
    (dual : ∀ i : Member g d, Gal i.K →* Matrix.GeneralLinearGroup (Fin (2*g)) ℤ_[p])
    (S : Set (Subgroup Ambient)) (fin : S.Finite)
    (fg : ∀ H ∈ S, ∃ T : Finset H, Dense (Subgroup.closure (T : Set H) : Set H))
    (fibres : ∀ i, ∃ H ∈ S, ∃ (K : Type) (_ : Field K) (_ : NumberField K)
        (E : IntermediateField K (AlgebraicClosure K)) (_ : FiniteDimensional K E),
        Module.finrank K E ≤ d ∧
        ∃ ρ : (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) →* H,
        Function.Surjective ρ ∧ Continuous ρ ∧ ∃ a : Ambient,
          ((MulAut.conj a).toMonoidHom.comp (zarhinRep analytic i (dual i))).range =
          E.fixingSubgroup.map (H.subtype.comp ρ)) :
    IntegralTypes g d p := by
  apply integralTypes_of_zarhin analytic dual
  exact specialized_images (fun i => zarhinRep analytic i (dual i)) S fin fg fibres

end Q473Plus
