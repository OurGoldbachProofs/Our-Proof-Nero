import Q484.Local.DiscJet
import Q484.Local.WeightedLetterIdentity

namespace Q484.PositiveSection
open Q484.Local Q484.Readout MvPolynomial
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1500000

variable {F σ : Type} [Field F] {n l : ℕ}

theorem zeroLetterCoeffBad (q : MvPolynomial σ F) (k : Fin l → ℕ) (hk : k ≠ 0) :
    letterCoeff q 0 k = 0 := by
  unfold letterCoeff
  refine Finset.sum_eq_zero fun m _ => ?_
  refine mul_eq_zero.mpr (Or.inr ?_)
  cases hm : m.support.toList with
  | nil => simp [letterProduct, hk]
  | cons i tail =>
    have hi : i ∈ m.support := Finset.mem_toList.mp (by rw [hm]; simp)
    have hpos := Finsupp.mem_support_iff.mp hi
    obtain ⟨u,hu⟩ := Nat.exists_eq_succ_of_ne_zero hpos
    rw [letterProduct, hu, letterPower]
    simp [jetConvolution]

theorem zeroDiscBad (h : Fin l ≃ Unit ⊕ (Option (Fin n) × Fin n)) (x y : F)
    (A J : ℕ) (q : MvPolynomial σ F) (j : Fin l → ℕ) :
    discJet h x A J (letterCoeff q 0) j = discJet h y A J (letterCoeff q 0) j := by
  unfold discJet
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => ?_
  by_cases hk : k = 0
  · subst k
    simp [discWeight]
  · simp [zeroLetterCoeffBad q k hk]

end Q484.PositiveSection
#print axioms Q484.PositiveSection.zeroDiscBad
