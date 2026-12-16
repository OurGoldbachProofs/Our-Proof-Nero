import Q484.Criterion.JetCoefficients

namespace Q484.Criterion
open MvPolynomial Q484.Readout Q484.Main

variable {ι F K L : Type} [Field F] [CharZero F] [NormedField K] [CharZero K]
    [Field L] [CharZero L]

theorem discAevalZero (φ : K →+* L) (x : ι → K) (v : ι → L)
    (hx : φ ∘ x = v) (f : MvPolynomial ι ℚ) (hf : aeval v f = 0) :
    aeval x f = 0 := by
  have he : φ.toRatAlgHom.comp (aeval x) = aeval v := by
    ext i
    rw [AlgHom.comp_apply, aeval_X, aeval_X]
    exact congrFun hx i
  apply φ.injective
  rw [map_zero]
  exact (DFunLike.congr_fun he f).trans hf

theorem discJetTrue [Fintype ι] [DecidableEq ι] (σ : F →+* K) (φ : K →+* L)
    (x : ι → K) (v : ι → L) (hx : φ ∘ x = v) (k : ℕ) (a : ι → ℤ)
    (f : MvPolynomial ι ℚ) (hf : aeval v f = 0) :
    ∀ w, eval x (MvPolynomial.map σ (jetCoefficients F k a f w)) =
      pureCoordinates k (jetDirection ι K) w := by
  intro w
  exact congrFun (jetCoefficients_true σ.toRatAlgHom k a f x
    (discAevalZero φ x v hx f hf)) w

end Q484.Criterion
