import Q484.Local.LetterTrace
import Q484.Local.LetterWord

namespace Q484.Local
open NumberField IsDedekindDomain Q484.Division Q484.Criterion Q484.Smooth

/-- A test matrix can cancel a different denominator on each source row.
The estimate is independent of the matrix size and extension degree. -/
theorem testedLetterTrace {Base F L Y : Type} [Field Base] [NumberField Base]
    [Field F] [NumberField F] [Algebra Base F] [FiniteDimensional Base F]
    [NormedField L] [IsAlgClosed L] [IsUltrametricDist L] [Algebra Base L]
    [Fintype Y] [DecidableEq Y]
    (p : ℕ) [Fact p.Prime] (hn : ‖(p : L)‖ = (p : ℝ)⁻¹)
    (place : Ideal (𝓞 Base)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    (hplace : place = markedPlace (algebraMap Base L))
    (U T : Matrix Y Y F) (D : ↥(primesOverFinset place (𝓞 F)) → Y → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hu : ∀ v i j, ‖algebraMap F (receiveField F p place v) (U i j)‖ ≤ D v i)
    (ht : ∀ v i j, D v i * ‖algebraMap F (receiveField F p place v) (T j i)‖ ≤ B) :
    ‖algebraMap Base L (Algebra.trace Base F (U * T).trace)‖ ≤ B := by
  apply letterTrace p hn place hplace
  intro v
  rw [Matrix.trace, map_sum]
  apply receiving_sum (receive_ultra F p place v) _ hB
  intro i
  simp only [Matrix.diag_apply, Matrix.mul_apply, map_sum]
  apply receiving_sum (receive_ultra F p place v) _ hB
  intro j
  rw [map_mul, norm_mul]
  exact (mul_le_mul_of_nonneg_right (hu v i j) (norm_nonneg _)).trans (ht v i j)

end Q484.Local
