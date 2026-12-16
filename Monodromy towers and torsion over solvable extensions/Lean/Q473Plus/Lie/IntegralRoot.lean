import Mathlib
namespace Q473Plus.Lie.Greenberg
open Polynomial IntermediateField

theorem integral_root {R K E : Type*} [CommRing R] [IsDomain R] [Field K] [Field E]
    [Algebra R E] [FaithfulSMul R E] [Algebra K E] [IsAlgClosed E]
    [Algebra.IsAlgebraic K E] (M : R[X]) (hm : M.Monic) (hd : 0 < M.natDegree) :
    ∃ z : E, aeval z M = 0 ∧ IsIntegral R z ∧
      ∃ S : IntermediateField K E, FiniteDimensional K S ∧ z ∈ S := by
  have hdeg : M.degree ≠ 0 := by
    rw [degree_eq_natDegree hm.ne_zero]
    exact_mod_cast hd.ne'
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_aeval_eq_zero E M hdeg
  refine ⟨z,hz,⟨M,hm,hz⟩,IntermediateField.adjoin K {z},?_,?_⟩
  · exact IntermediateField.adjoin.finiteDimensional
      (Algebra.IsAlgebraic.isAlgebraic (R := K) z).isIntegral
  · exact IntermediateField.subset_adjoin K _ (Set.mem_singleton z)

theorem chart_divisor {R S : Type*} [CommRing R] [IsDomain R] [ValuationRing R] [CommRing S]
    (e : R →+* S) (q p : R) (s : ℕ) (h : ¬ p^s ∣ q) : e q ∣ e p ^ s := by
  rw [← map_pow]
  exact map_dvd e ((ValuationRing.dvd_total q (p^s)).resolve_right h)

end Q473Plus.Lie.Greenberg

