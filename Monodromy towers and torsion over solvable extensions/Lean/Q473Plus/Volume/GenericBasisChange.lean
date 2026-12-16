import Q473Plus.Volume.GenericCanonicalPull

namespace Q473Plus.Volume.Cartier

variable {d : ℕ} {K L : Type} [Field K] [Field L]
    [Algebra ℂ K] [Algebra ℂ L] [Algebra K L] [IsScalarTower ℂ K L]
    [FiniteDimensional K L]

theorem pulled_basis_determinant (B B' : Module.Basis (Fin d) K (KaehlerDifferential ℂ K)) :
    (pulledDifferentialBasis L B).det (pulledDifferentialBasis L B') =
      algebraMap K L (B.det B') := by
  rw [Module.Basis.det_apply, Module.Basis.det_apply, RingHom.map_det]
  apply congrArg Matrix.det
  apply Matrix.ext
  intro i j
  change (pulledDifferentialBasis L B).repr (pulledDifferentialBasis L B' j) i =
    algebraMap K L (B.repr (B' j) i)
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  letI := Algebra.FormallyEtale.of_isSeparable K L
  let e := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale ℂ K L
  change (B.baseChange L).repr (e.symm (e (B'.baseChange L j))) i = _
  rw [LinearEquiv.symm_apply_apply,
    Module.Basis.baseChange_apply, Module.Basis.baseChange_repr_tmul, Algebra.smul_def, mul_one]

theorem canonical_change_relation
    (B B' : Module.Basis (Fin d) K (KaehlerDifferential ℂ K))
    (C C' : Module.Basis (Fin d) L (KaehlerDifferential ℂ L))
    (m : ℕ) (A : Submodule ℂ K) (s : A) (den coeff : L)
    (source : algebraMap K L s.val * den = algebraMap K L (B.det B') ^ m * coeff) :
    genericCanonicalPull B C m A s * den =
      C.det C' ^ m * (C'.det (pulledDifferentialBasis L B') ^ m * coeff) := by
  change (C.det (pulledDifferentialBasis L B) ^ m * algebraMap K L s.val) * den = _
  rw [mul_assoc, source, ← pulled_basis_determinant, ← mul_assoc, ← mul_pow,
    Module.Basis.det_mul_det, ← mul_assoc, ← mul_pow, Module.Basis.det_mul_det]

end Q473Plus.Volume.Cartier
