import Q473Plus.BlockRepresentation
namespace Q473Plus
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
variable {p g d : ℕ} [Fact p.Prime] {M : Type} [Fintype M] [DecidableEq M]

noncomputable def tateRep (analytic : GeometricUniformisation) (p : ℕ) [Fact p.Prime]
    (i : Member g d) :=
  LayerCoordinates.representation (Gal i.K) (actualCoordinates analytic p i)

theorem integralTypes_of_product (analytic : GeometricUniformisation)
    (τ : ∀ i : Member g d, Gal i.K →* Matrix.GeneralLinearGroup M ℤ_[p])
    (images : ∃ S : Set (Subgroup (Matrix.GeneralLinearGroup (Fin (2*g) ⊕ M) ℤ_[p])),
      S.Finite ∧ ∀ i, ∃ a : Matrix.GeneralLinearGroup (Fin (2*g) ⊕ M) ℤ_[p],
        ((MulAut.conj a).toMonoidHom.comp (blockRep (tateRep analytic p i) (τ i))).range ∈ S) :
    IntegralTypes g d p := by
  exact integralTypes_of_enlarged analytic (fun i => blockRep (tateRep analytic p i) (τ i))
    (fun _ => blockIn) (fun _ => blockOut) (fun _ => block_retract)
    (fun i x => block_inc (tateRep analytic p i x) (τ i x))
    (fun i x => block_pr (tateRep analytic p i x) (τ i x)) images
end Q473Plus
