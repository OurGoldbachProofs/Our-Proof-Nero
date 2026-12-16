import Q484.Signed.SigmaPointValue
import Q484.Signed.SigmaSubstValue

namespace Q484.Signed
open PowerSeries
variable {K : Type*} [NormedField K]

def SigmaGermValue (F : LaurentSeries K) (z v : K) : Prop :=
  ∃ n : ℕ, ∃ u : PowerSeries K,
    algebraMap (PowerSeries K) (LaurentSeries K) (X^n) * F =
      algebraMap (PowerSeries K) (LaurentSeries K) u ∧ SeriesValue z u (z^n*v)

theorem SigmaGermValue.const (z a : K) :
    SigmaGermValue (algebraMap K (LaurentSeries K) a) z a := by
  refine ⟨0,C a,?_,by simpa using SeriesValue.const z a⟩
  rw [pow_zero,map_one,one_mul]
  symm
  change ((C a : PowerSeries K) : LaurentSeries K) = _
  ext j
  rw [PowerSeries.coeff_coe, LaurentSeries.algebraMap_apply, HahnSeries.C_apply]
  by_cases hj : j = 0
  · subst j
    simp
  · rw [HahnSeries.coeff_single_of_ne (by omega)]
    split_ifs
    · rfl
    · simp [PowerSeries.coeff_C, hj]

end Q484.Signed
