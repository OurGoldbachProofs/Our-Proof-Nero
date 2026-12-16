import Q473Plus.ProductImages

namespace Q473Plus
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
variable {p g d : ℕ} [Fact p.Prime]

noncomputable def zarhinRep (analytic : GeometricUniformisation) (i : Member g d)
    (dual : Gal i.K →* Matrix.GeneralLinearGroup (Fin (2*g)) ℤ_[p]) :=
  let original := tateRep analytic p i
  let pair := blockRep original dual
  blockRep original (blockRep dual (blockRep pair (blockRep pair pair)))

theorem integralTypes_of_zarhin (analytic : GeometricUniformisation)
    (dual : ∀ i : Member g d, Gal i.K →* Matrix.GeneralLinearGroup (Fin (2*g)) ℤ_[p])
    (images : ∃ S : Set (Subgroup _), S.Finite ∧ ∀ i, ∃ a,
        ((MulAut.conj a).toMonoidHom.comp (zarhinRep analytic i (dual i))).range ∈ S) :
    IntegralTypes g d p := by
  let pair (i : Member g d) := blockRep (tateRep analytic p i) (dual i)
  exact integralTypes_of_product analytic (fun i => blockRep (dual i)
    (blockRep (pair i) (blockRep (pair i) (pair i)))) images
end Q473Plus
