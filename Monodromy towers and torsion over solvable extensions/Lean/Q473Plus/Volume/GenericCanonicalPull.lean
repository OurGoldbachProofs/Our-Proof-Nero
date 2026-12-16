import Q473Plus.Volume.KaehlerTop

namespace Q473Plus.Volume.Cartier

variable {d : ℕ} {K L : Type} [Field K] [Field L]
    [Algebra ℂ K] [Algebra ℂ L] [Algebra K L] [IsScalarTower ℂ K L]
    [FiniteDimensional K L]

noncomputable def pulledDifferentialBasis (L : Type) [Field L]
    [Algebra ℂ L] [Algebra K L] [IsScalarTower ℂ K L] [FiniteDimensional K L]
    (B : Module.Basis (Fin d) K (KaehlerDifferential ℂ K)) :
    Module.Basis (Fin d) L (KaehlerDifferential ℂ L) := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  letI := Algebra.FormallyEtale.of_isSeparable K L
  exact (B.baseChange L).map (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale ℂ K L)

noncomputable def genericCanonicalPull
    (B : Module.Basis (Fin d) K (KaehlerDifferential ℂ K))
    (C : Module.Basis (Fin d) L (KaehlerDifferential ℂ L))
    (m : ℕ) (A : Submodule ℂ K) : A →ₗ[ℂ] L :=
  (C.det (pulledDifferentialBasis L B) ^ m) •
    ((IsScalarTower.toAlgHom ℂ K L).toLinearMap.comp A.subtype)

theorem genericCanonicalPull_injective
    (B : Module.Basis (Fin d) K (KaehlerDifferential ℂ K))
    (C : Module.Basis (Fin d) L (KaehlerDifferential ℂ L))
    (m : ℕ) (A : Submodule ℂ K) :
    Function.Injective (genericCanonicalPull B C m A) := by
  intro x y h
  apply Subtype.ext
  apply (algebraMap K L).injective
  exact mul_left_cancel₀ (pow_ne_zero m (C.isUnit_det (pulledDifferentialBasis L B)).ne_zero) h

end Q473Plus.Volume.Cartier
