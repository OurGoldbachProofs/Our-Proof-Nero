import Q484.Signed.CMDenReduced

namespace Q484.Signed
open Polynomial Filter

theorem cm_rat_integral_cofinite (a : ℚ) :
    ∀ᶠ q : Nat.Primes in cofinite, padicNorm q.val a ≤ 1 := by
  have fin : ((fun q : Nat.Primes => q.val) ⁻¹' Set.Iic a.den).Finite :=
    (Set.finite_Iic a.den).preimage Subtype.val_injective.injOn
  filter_upwards [fin.eventually_cofinite_notMem] with q hq
  haveI : Fact q.val.Prime := ⟨q.property⟩
  have nd : ¬ q.val ∣ a.den := fun h => hq (Nat.le_of_dvd a.den_pos h)
  have hd : padicNorm q.val a.den = 1 := (padicNorm.nat_eq_one_iff a.den).mpr nd
  calc
    padicNorm q.val a = padicNorm q.val ((a.num : ℚ) / a.den) :=
      congrArg (padicNorm q.val) (Rat.num_div_den a).symm
    _ ≤ 1 := by rw [padicNorm.div, hd, div_one]; exact padicNorm.of_int _

theorem cm_integral_cofinite (A : ℚ[X]) :
    ∀ᶠ q : Nat.Primes in cofinite, cmIntegralAt q.val A := by
  have hs : ∀ᶠ q : Nat.Primes in cofinite, ∀ i ∈ A.support, padicNorm q.val (A.coeff i) ≤ 1 :=
    (eventually_all_finset A.support).mpr fun i _ => cm_rat_integral_cofinite (A.coeff i)
  filter_upwards [hs] with q hq
  intro i
  by_cases hi : i ∈ A.support
  · exact hq i hi
  · have hz : A.coeff i = 0 := by
      by_contra hn
      exact hi (Polynomial.mem_support_iff.mpr hn)
    rw [hz, padicNorm.zero]
    exact zero_le_one

theorem cm_den_finite_bad (A B U V : ℚ[X]) :
    ∀ᶠ q : Nat.Primes in cofinite,
      cmIntegralAt q.val A ∧ cmIntegralAt q.val B ∧ cmIntegralAt q.val U ∧ cmIntegralAt q.val V :=
  (cm_integral_cofinite A).and ((cm_integral_cofinite B).and
    ((cm_integral_cofinite U).and (cm_integral_cofinite V)))

end Q484.Signed
