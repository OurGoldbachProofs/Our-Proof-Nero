import Q484.Local.LetterWord
namespace Q484.Local
open NumberField IsDedekindDomain Q484.Division

theorem supportedTrace {F K I X : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra K F] [Fintype I] [DecidableEq I]
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 K)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})] (v : ↥(primesOverFinset place (𝓞 F)))
    (row : I → X) (bad : Finset X) (U : Matrix I I F) (B : ℝ) (hb : 0 ≤ B)
    (hu : ∀ i, row i ∉ bad → ∀ j,
      ‖algebraMap F (receiveField F p place v) (U i j)‖ ≤ B)
    (T : Matrix I I (receiveField F p place v)) (R : ℝ) (hr : 0 ≤ R)
    (ht : ∀ i j, ‖T j i‖ ≤ R) (hs : ∀ i, row i ∈ bad → ∀ j, T j i = 0) :
    ‖(U.map (algebraMap F (receiveField F p place v)) * T).trace‖ ≤ B * R := by
  classical
  rw [Matrix.trace]
  apply receiving_sum (receive_ultra F p place v) _ (mul_nonneg hb hr)
  intro i
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.map_apply]
  apply receiving_sum (receive_ultra F p place v) _ (mul_nonneg hb hr)
  intro j
  by_cases hi : row i ∈ bad
  · rw [hs i hi j, mul_zero, norm_zero]
    exact mul_nonneg hb hr
  · rw [norm_mul]
    exact mul_le_mul (hu i hi j) (ht i j) (norm_nonneg _) hb

end Q484.Local
