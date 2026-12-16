import Q484.JointCrystal.PhysicalLevel

namespace Q484.JointCrystal
open Q484.Crystal MvPolynomial

variable {ι κ K H F : Type} [Fintype (Col ι κ)] [DecidableEq (Col ι κ)]
  [Field K] [CharZero K] [Field F] [CharZero F] [Algebra F K]
  [Algebra.IsAlgebraic ℚ F] [IsScalarTower ℚ F K]
  [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- The archimedean periods and the arithmetic data are shared by all
three conclusions. No integer nonvanishing test is assumed. -/
theorem comparison_consequences [IsAlgClosed K]
    (A : Matrix (Fin 2) (Fin 2) F) (mp : MarkIndex ι κ → K)
    (B T : Matrix (Fin 2) (Fin 2) K) (hb : B.det = 1)
    (ht : T = B⁻¹ * A.map (algebraMap F K) * B)
    (hsep : (A.map (algebraMap F K)).trace ^ 2 ≠ 4 * (A.map (algebraMap F K)).det)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hu : U.det ≠ 0)
    (cmp : PhysicalComparison H mp B U) :
    RingHom.ker (aeval (markedEntries mp B) :
      MvPolynomial (MarkIndex ι κ ⊕ (Fin 2 × Fin 2)) F →ₐ[F] K).toRingHom =
      Ideal.span {detRelation (MarkIndex ι κ) F} ∧
    KatzOrbit F T ∧
    AlgebraicIndependent (IntermediateField.adjoin F
      (Set.range (fun ij : Fin 2 × Fin 2 => T ij.1 ij.2))) mp := by
  have levels := physical_levels mp B U hb hu cmp
  exact ⟨jointKernel mp B hb levels,jointFrobenius A mp B T hb ht hsep levels⟩

end Q484.JointCrystal
