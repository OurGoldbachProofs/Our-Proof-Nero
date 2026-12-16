import Q484.Curve.Quintic

namespace Q484.Curve
open Polynomial NumberField
abbrev FrobThreeField := (descentQuintic ℚ).SplittingField

set_option maxHeartbeats 800000 in
theorem quinticFrobThree :
    ∃ (Q : Ideal (𝓞 FrobThreeField)) (_ : Q.IsMaximal) (σ : (descentQuintic ℚ).Gal),
      CharP ((𝓞 FrobThreeField) ⧸ Q) 3 ∧
      ∀ x : 𝓞 FrobThreeField, Ideal.Quotient.mk Q (σ • x) = (Ideal.Quotient.mk Q x)^3 := by
  let : NumberField FrobThreeField := {}
  have : IsGalois ℚ FrobThreeField := {}
  let P : Ideal ℤ := Ideal.span {(3 : ℤ)}
  have hp : P.IsPrime := (Ideal.span_singleton_prime (by norm_num : (3 : ℤ) ≠ 0)).mpr
    (by norm_num)
  have hm : P.IsMaximal := hp.isMaximal (by simp [P])
  obtain ⟨Q, _, hQ, hP⟩ := Ideal.exists_ideal_over_prime_of_isIntegral P
    (⊥ : Ideal (𝓞 FrobThreeField)) (by
      intro x hx
      change algebraMap ℤ (𝓞 FrobThreeField) x = 0 at hx
      have : x = 0 := (FaithfulSMul.algebraMap_injective ℤ (𝓞 FrobThreeField))
        (hx.trans (map_zero _).symm)
      simp [this])
  have : Q.LiesOver P := ⟨hP.symm⟩
  have hmax : Q.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal Q P
  have : Algebra.IsInvariant ℤ (𝓞 FrobThreeField) (descentQuintic ℚ).Gal := by
    obtain ⟨hinv⟩ := Algebra.isInvariant_of_isGalois ℤ ℚ FrobThreeField (𝓞 FrobThreeField)
    constructor
    intro x hx
    apply hinv x
    intro g
    change galRestrict ℤ ℚ FrobThreeField (𝓞 FrobThreeField) g x = x
    apply (IsFractionRing.injective (𝓞 FrobThreeField) FrobThreeField)
    rw [algebraMap_galRestrict_apply]
    exact congrArg (algebraMap (𝓞 FrobThreeField) FrobThreeField) (hx g)
  have hthree : (3 : 𝓞 FrobThreeField) ∈ Q := by
    have h : (3 : ℤ) ∈ Ideal.under ℤ Q := by rw [hP]; exact Ideal.subset_span (by simp)
    change algebraMap ℤ (𝓞 FrobThreeField) 3 ∈ Q at h
    simpa using h
  have hn : Fact (Q ≠ ⊥) := ⟨by
    intro he
    rw [he] at hthree
    norm_num at hthree⟩
  obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant ℤ (descentQuintic ℚ).Gal Q
  refine ⟨Q, hmax, σ, ?_, fun x => ?_⟩
  · constructor
    intro n
    rw [← map_natCast (Ideal.Quotient.mk Q), Ideal.Quotient.eq_zero_iff_mem]
    have e : (n : ℤ) ∈ Ideal.under ℤ Q ↔ (n : 𝓞 FrobThreeField) ∈ Q := by
      change algebraMap ℤ (𝓞 FrobThreeField) (n : ℤ) ∈ Q ↔ _
      simp
    rw [← e, hP, Ideal.mem_span_singleton]
    exact_mod_cast (Iff.rfl : 3 ∣ n ↔ 3 ∣ n)
  · have hc : Nat.card (ℤ ⧸ Ideal.under ℤ Q) = 3 := by
      rw [hP]
      exact (Nat.card_congr (Int.quotientSpanNatEquivZMod 3).toEquiv).trans
        (by simp [Nat.card_eq_fintype_card])
    have he := AlgHom.IsArithFrobAt.mk_apply hσ x
    rw [hc] at he
    exact he

end Q484.Curve

