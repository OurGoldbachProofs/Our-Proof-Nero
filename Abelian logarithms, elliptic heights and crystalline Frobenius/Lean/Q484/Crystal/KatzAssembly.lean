import Q484.Crystal.Katz
import Q484.Crystal.KatzOrbit

namespace Q484.Crystal

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

theorem katz_eigenlines [Infinite F] {M : Matrix (Fin 2) (Fin 2) K}
    (gen : KatzOrbit F M) (a : Fin 2 → F) (hne : a 0 ≠ a 1)
    (x : Fin 2 → K) (eigen : ∀ i, KatzEigen M (algebraMap F K (a i)) (x i)) :
    AlgebraicIndependent F x := by
  have e : x = fun i => (algebraMap F K (a i) - M 1 1) / M 1 0 := by
    funext i
    rw [eq_div_iff (katz_lower gen)]
    linear_combination (eigen i).2
  rw [e]
  exact katz_independent gen a hne

variable [CharZero K] [CharZero F]

theorem katz_value_of_orbit {M : Matrix (Fin 2) (Fin 2) K}
    (gen : KatzOrbit F M) (a : Fin 2 → F) (hne : a 0 ≠ a 1)
    (x : Fin 2 → K) (eigen : ∀ i, KatzEigen M (algebraMap F K (a i)) (x i))
    {value : K} (hv : 12 * x 0 = value) : Transcendental ℚ value := by
  have hi := katz_eigenlines gen a hne x eigen
  have hq : AlgebraicIndependent ℚ x := hi.restrictScalars (algebraMap ℚ F).injective
  exact katz_transcendental (hq.transcendental 0) hv

-- SB Cor. 8.3 and Mohajer (7.5), followed by the crystalline
-- genericity theorem for the resulting non-CM model. The first eigenline
-- is the unit-root line, with value zero by Mohajer (7.1).
theorem katz_zero_of_model (F : Type*) [Field F] [CharZero F] [Algebra F K]
    {j : K} (h0 : j ≠ 0) (h1728 : j ≠ 1728)
    (model : IsAlgebraic ℚ j → j ≠ 0 → j ≠ 1728 →
      ∃ (M : Matrix (Fin 2) (Fin 2) K) (a : Fin 2 → F) (x : Fin 2 → K),
        KatzOrbit F M ∧ a 0 ≠ a 1 ∧
        (∀ i, KatzEigen M (algebraMap F K (a i)) (x i)) ∧ 12 * x 0 = 0) :
    Transcendental ℚ j := by
  intro hj
  obtain ⟨M,a,x,gen,hne,eigen,hv⟩ := model hj h0 h1728
  exact katz_value_of_orbit gen a hne x eigen hv isAlgebraic_zero

end Q484.Crystal
