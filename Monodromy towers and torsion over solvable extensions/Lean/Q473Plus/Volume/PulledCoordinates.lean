import Q473Plus.Volume.GenericBasisChange

namespace Q473Plus.Volume.Cartier

variable {d : ℕ} {K L : Type} [Field K] [Field L]
    [Algebra ℂ K] [Algebra ℂ L] [Algebra K L] [IsScalarTower ℂ K L]
    [FiniteDimensional K L]

theorem pulled_coordinate_basis
    (B : Module.Basis (Fin d) K (KaehlerDifferential ℂ K)) (x : Fin d → K)
    (h : ∀ i, KaehlerDifferential.D ℂ K (x i) = B i) (i : Fin d) :
    pulledDifferentialBasis L B i = KaehlerDifferential.D ℂ L (algebraMap K L (x i)) := by
  let _ : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  let _ := Algebra.FormallyEtale.of_isSeparable K L
  unfold pulledDifferentialBasis
  rw [Module.Basis.map_apply, Module.Basis.baseChange_apply, ← h i]
  symm
  rw [← LinearEquiv.symm_apply_eq]
  exact KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap ℂ K L (x i)

theorem generic_jacobian_determinant
    (B : Module.Basis (Fin d) K (KaehlerDifferential ℂ K)) (x : Fin d → K)
    (h : ∀ i, KaehlerDifferential.D ℂ K (x i) = B i)
    (C : Module.Basis (Fin d) L (KaehlerDifferential ℂ L)) :
    C.det (pulledDifferentialBasis L B) =
      (Matrix.of fun i j => coordinateDerivation C j (algebraMap K L (x i))).det := by
  have he : ⇑(pulledDifferentialBasis L B) =
      fun i => KaehlerDifferential.D ℂ L (algebraMap K L (x i)) :=
    funext (pulled_coordinate_basis B x h)
  rw [he]
  exact top_differential_coefficient C (fun i => algebraMap K L (x i))

end Q473Plus.Volume.Cartier
