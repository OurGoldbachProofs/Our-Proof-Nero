import Mathlib

namespace Q484.Local
open MvPolynomial
open scoped Classical

variable {l : ℕ} {F : Type} [NormedField F]

theorem discCoeffEval (ξ : Fin l → F) (p : MvPolynomial (Fin l) F) :
    (∑' j : Fin l → ℕ, p.coeff (Finsupp.equivFunOnFinite.symm j) *
      ∏ i, ξ i ^ j i) = eval ξ p := by
  let f := fun d : Fin l →₀ ℕ => p.coeff d * ∏ i, ξ i ^ d i
  trans ∑' d, f d
  · simpa [f] using Finsupp.equivFunOnFinite.symm.tsum_eq f
  · rw [MvPolynomial.eval_eq']
    apply tsum_eq_sum
    intro d hd
    simp only [f, notMem_support_iff.mp hd, zero_mul]

theorem discTranslatedEval [CompleteSpace F] (w ξ : Fin l → F) (P : (Fin l → ℕ) → F)
    {value : F}
    (hs : Summable (fun z : (Fin l → ℕ) × (Fin l → ℕ) =>
      P z.1 * (∏ i, (X i + C (w i)) ^ z.1 i).coeff (Finsupp.equivFunOnFinite.symm z.2) *
        ∏ i, ξ i ^ z.2 i))
    (hv : HasSum (fun k : Fin l → ℕ => P k * ∏ i, (ξ i + w i) ^ k i) value) :
    HasSum (fun z : (Fin l → ℕ) × (Fin l → ℕ) =>
      P z.1 * (∏ i, (X i + C (w i)) ^ z.1 i).coeff (Finsupp.equivFunOnFinite.symm z.2) *
        ∏ i, ξ i ^ z.2 i) value := by
  suffices he : (∑' z : (Fin l → ℕ) × (Fin l → ℕ),
      P z.1 * (∏ i, (X i + C (w i)) ^ z.1 i).coeff (Finsupp.equivFunOnFinite.symm z.2) *
        ∏ i, ξ i ^ z.2 i) = value by
    exact he ▸ hs.hasSum
  rw [hs.tsum_prod, ← hv.tsum_eq]
  apply tsum_congr
  intro k
  simp only [mul_assoc, tsum_mul_left, discCoeffEval, map_prod, map_pow, map_add,
    eval_X, eval_C]

end Q484.Local
