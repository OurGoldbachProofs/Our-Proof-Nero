import Q484.Signed.SigmaRegularCurve
namespace Q484.Signed
open PowerSeries
variable {K U P : Type*} [Field K] [Field U] [Algebra K U]
    (F : P → U →ₐ[K] LaurentSeries K)

def sigmaDoublePoles := {x : U // ∀ q, ∃ y : PowerSeries K,
    algebraMap (PowerSeries K) (LaurentSeries K) y =
      algebraMap (PowerSeries K) (LaurentSeries K) (X ^ 2) * F q x}

noncomputable def sigmaLocalExpansion (x : sigmaDoublePoles F) (q : P) :
    PowerSeries K := Classical.choose (x.property q)

theorem sigmaLocalExpansion_spec (x : sigmaDoublePoles F) (q : P) :
    algebraMap (PowerSeries K) (LaurentSeries K) (sigmaLocalExpansion F x q) =
      algebraMap (PowerSeries K) (LaurentSeries K) (X ^ 2) * F q x.val :=
  Classical.choose_spec (x.property q)

noncomputable def sigmaDoubleConstant (c : K) : sigmaDoublePoles F := by
  refine ⟨algebraMap K U c, fun q => ⟨X ^ 2 * C c, ?_⟩⟩
  rw [map_mul, AlgHom.commutes]
  congr 1

theorem sigmaDoublePoles_lift (r : U) (e : P → PowerSeries K)
    (he : ∀ q, algebraMap (PowerSeries K) (LaurentSeries K) (e q) =
      algebraMap (PowerSeries K) (LaurentSeries K) (X ^ 2) * F q r) :
    ∃ x : sigmaDoublePoles F, x.val = r ∧ sigmaLocalExpansion F x = e := by
  let x : sigmaDoublePoles F := ⟨r, fun q => ⟨e q, he q⟩⟩
  refine ⟨x, rfl, funext fun q => ?_⟩
  exact IsFractionRing.injective (PowerSeries K) (LaurentSeries K)
    ((sigmaLocalExpansion_spec F x q).trans (he q).symm)

theorem sigmaDoublePoles_injective : Function.Injective (fun x : sigmaDoublePoles F => x.val) :=
  fun _ _ h => Subtype.ext h

end Q484.Signed
