import Q484.JointCrystal.CurveFullWindow
import Q484.JointCrystal.CurveUnscale

namespace Q484.JointCrystal
open Q484.Crystal Q484.Height Q484.Criterion Q484.Readout MvPolynomial
variable {I K F : Type} [LinearOrder I] [Finite I] [Finite (PairIndex I)]
  [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))] [Field K] [CharZero K]
  [Field F] [CharZero F] [Algebra F K] [Algebra.IsAlgebraic ℚ F] [IsScalarTower ℚ F K]
local notation "J" => PairIndex I

theorem curve_conclusion [IsAlgClosed K] (a : ℤ) (ha : a ≠ 0)
    (l : I → Fin 2 → K) (g : J → K)
    (A : Matrix (Fin 2) (Fin 2) F) (B T : Matrix (Fin 2) (Fin 2) K) (hb : B.det = 1)
    (ht : T = B⁻¹ * A.map (algebraMap F K) * B)
    (hsep : (A.map (algebraMap F K)).trace ^ 2 ≠ 4 * (A.map (algebraMap F K)).det)
    (e₀ : ℤ) (U D : Matrix (Fin 2) (Fin 2) ℂ)
    (m : MarkIndex I J → ℂ) (hu : U.det ≠ 0) (hd : D.det = 1)
    (data : CurveFullWindowInput e₀ (scaledMarks (a : K) l g) B U (rawFrame U D m)) :
    RingHom.ker (aeval (markedEntries (originalMarks l g) B) :
      MvPolynomial (MarkIndex I J ⊕ (Fin 2 × Fin 2)) F →ₐ[F] K).toRingHom =
      Ideal.span {detRelation (MarkIndex I J) F} ∧ KatzOrbit F T ∧
    AlgebraicIndependent (IntermediateField.adjoin F
      (Set.range (fun ij : Fin 2 × Fin 2 => T ij.1 ij.2))) (originalMarks l g) := by
  have cmp := physical_of_curveFullWindow e₀ _ B U D m hu hd data
  have tests := originalMarks_tests a ha l g B (integerTests_by_degree _ B U hb hu cmp)
  refine ⟨?_,orbit_of_double_frame A (originalMarks l g) B T hb ht hsep ?_,
    marked_over_frobenius_of_integer_tests A (originalMarks l g) B T hb ht hsep tests⟩
  · ext p
    rw [RingHom.mem_ker, Ideal.mem_span_singleton]
    exact kernel_principal hb tests p
  · intro p hp n z
    exact (kernel_iff hb tests p).mp hp n _ (fiveShears_det z)

end Q484.JointCrystal
