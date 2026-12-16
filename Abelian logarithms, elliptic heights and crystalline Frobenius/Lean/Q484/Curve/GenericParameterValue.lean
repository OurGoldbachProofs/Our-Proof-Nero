import Q484.Curve.TranscendentalSupport

namespace Q484.Curve

variable {F R L : Type} [Field F] [IsAlgClosed F] [CommRing R] [IsDomain R]
    [Field L] [Algebra F R] [Algebra F L]

theorem generic_parameter_value_of_injective
    (x : R →ₐ[F] L) (hi : Function.Injective x) (t : R)
    {M : Type*} [AddCommGroup M] [Module F M] [Module R M]
    (D : Derivation F R M) (ht : D t ≠ 0) : Transcendental F (x t) := by
  intro h
  have surj : Function.Bijective (algebraMap F (algebraicClosure F L)) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  obtain ⟨b,hb⟩ := surj.2 ⟨_,mem_algebraicClosure_iff.mpr h⟩
  have he : algebraMap F L b = x t :=
    congrArg (fun z : algebraicClosure F L => (z : L)) hb
  have e := hi ((x.commutes b).trans he)
  exact ht (e ▸ D.map_algebraMap b)

theorem generic_parameter_value (x : R →ₐ[F] L) (hr : Algebra.trdeg F R ≤ 1)
    (s : R) (hs : Transcendental F (x s)) (t : R)
    (ht : letI := x.toRingHom.toAlgebra; ∃ D : Derivation F R L, D t ≠ 0) :
    Transcendental F (x t) := by
  letI := x.toRingHom.toAlgebra
  obtain ⟨D,hD⟩ := ht
  exact generic_parameter_value_of_injective x (affine_transcendental_injective x hr s hs) t D hD

theorem generic_parameter_value_fraction (K : Type) [Field K] [Algebra R K]
    [IsFractionRing R K] [Algebra F K] [IsScalarTower F R K]
    (x : R →ₐ[F] L) (hk : Algebra.trdeg F K ≤ 1)
    (s : R) (hs : Transcendental F (x s)) (t : R)
    (ht : letI := x.toRingHom.toAlgebra; ∃ D : Derivation F R L, D t ≠ 0) :
    Transcendental F (x t) :=
  generic_parameter_value x ((trdeg_le_of_injective (IsScalarTower.toAlgHom F R K)
    (IsFractionRing.injective R K)).trans hk) s hs t ht

end Q484.Curve
