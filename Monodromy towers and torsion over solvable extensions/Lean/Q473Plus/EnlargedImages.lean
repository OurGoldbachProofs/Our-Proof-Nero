import Q473Plus.ActualCoordinates
import Q473Plus.FiniteSummands
import Q473Plus.TransportSummand

namespace Q473Plus
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
variable {p g d : ℕ} [Fact p.Prime] {M : Type} [Fintype M] [DecidableEq M]

theorem integralTypes_of_enlarged (analytic : GeometricUniformisation)
    (σ : ∀ i : Member g d, Gal i.K →* Matrix.GeneralLinearGroup M ℤ_[p])
    (b : Member g d → Matrix M (Fin (2*g)) ℤ_[p])
    (r : Member g d → Matrix (Fin (2*g)) M ℤ_[p])
    (split : ∀ i, r i * b i = 1)
    (inc : ∀ (i : Member g d) (x : Gal i.K), b i *
      (LayerCoordinates.representation (Gal i.K) (actualCoordinates analytic p i) x).val =
      (σ i x).val * b i)
    (pr : ∀ (i : Member g d) (x : Gal i.K), r i * (σ i x).val =
      (LayerCoordinates.representation (Gal i.K) (actualCoordinates analytic p i) x).val * r i)
    (images : ∃ S : Set (Subgroup (Matrix.GeneralLinearGroup M ℤ_[p])), S.Finite ∧
      ∀ i, ∃ a : Matrix.GeneralLinearGroup M ℤ_[p],
        ((MulAut.conj a).toMonoidHom.comp (σ i)).range ∈ S) :
    IntegralTypes g d p := by
  classical
  obtain ⟨S,hS,h⟩ := images
  letI := hS.fintype
  choose a ha using h
  let code (i : Member g d) : S := ⟨_,ha i⟩
  apply integralTypes_of_summands (actualCoordinates analytic p) (fun H : S => H.val) code
  intro i
  exact summand_of_conjugate_range _ (σ i) (b i) (r i) (split i) (inc i) (pr i) (a i) _ rfl

end Q473Plus
