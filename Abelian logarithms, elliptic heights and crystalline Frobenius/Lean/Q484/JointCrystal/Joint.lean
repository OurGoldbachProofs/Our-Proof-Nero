import Q484.JointCrystal.KernelIdeal
import Q484.JointCrystal.Selection
import Q484.Crystal.Orbit

namespace Q484.JointCrystal
open Q484.Crystal MvPolynomial
variable {ι κ K H F : Type} [Fintype (Col ι κ)] [DecidableEq (Col ι κ)]
  [Field K] [CharZero K] [Field F] [CharZero F] [Algebra F K]
  [Algebra.IsAlgebraic ℚ F] [IsScalarTower ℚ F K]
  [NormedAddCommGroup H] [NormedSpace ℂ H]

theorem jointKernel (mp : MarkIndex ι κ → K) (B : Matrix (Fin 2) (Fin 2) K)
    (hb : B.det = 1) (levels : HasLevels H mp B) :
    RingHom.ker (aeval (markedEntries mp B) :
      MvPolynomial (MarkIndex ι κ ⊕ (Fin 2 × Fin 2)) F →ₐ[F] K).toRingHom =
      Ideal.span {detRelation (MarkIndex ι κ) F} := by
  ext p
  rw [RingHom.mem_ker, Ideal.mem_span_singleton]
  exact kernel_principal hb (integerTests_of_levels mp B hb levels) p

theorem jointFrobenius [IsAlgClosed K]
    (A : Matrix (Fin 2) (Fin 2) F) (mp : MarkIndex ι κ → K)
    (B T : Matrix (Fin 2) (Fin 2) K) (hb : B.det = 1)
    (ht : T = B⁻¹ * A.map (algebraMap F K) * B)
    (hsep : (A.map (algebraMap F K)).trace ^ 2 ≠ 4 * (A.map (algebraMap F K)).det)
    (levels : HasLevels H mp B) :
    KatzOrbit F T ∧
    AlgebraicIndependent (IntermediateField.adjoin F
      (Set.range (fun ij : Fin 2 × Fin 2 => T ij.1 ij.2))) mp := by
  have tests := integerTests_of_levels mp B hb levels
  refine ⟨orbit_of_double_frame A mp B T hb ht hsep ?_,
    marked_over_frobenius_of_integer_tests A mp B T hb ht hsep tests⟩
  intro p hp n z
  exact (kernel_iff hb tests p).mp hp n _ (fiveShears_det z)

end Q484.JointCrystal
