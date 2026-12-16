import Mathlib

namespace Q484.JointCrystal
open NumberField IsDedekindDomain

theorem curvePlaceOfMaximal {F : Type} [Field F] [NumberField F]
    (w : Ideal (𝓞 F)) [hw : w.IsMaximal] :
    ∃ v : HeightOneSpectrum (𝓞 F), v.asIdeal = w := by
  refine ⟨⟨w, inferInstance, ?_⟩, rfl⟩
  intro he
  let P : Ideal ℤ := Ideal.span {(2 : ℤ)}
  have hp : P.IsPrime := (Ideal.span_singleton_prime (by norm_num : (2 : ℤ) ≠ 0)).mpr
    (by norm_num)
  obtain ⟨Q, _, hQ, hP⟩ := Ideal.exists_ideal_over_prime_of_isIntegral P
    (⊥ : Ideal (𝓞 F)) (by
      intro x hx
      change algebraMap ℤ (𝓞 F) x = 0 at hx
      have : x = 0 := (FaithfulSMul.algebraMap_injective ℤ (𝓞 F))
        (hx.trans (map_zero _).symm)
      simp [this])
  have hm : P.IsMaximal := hp.isMaximal (by simp [P])
  have : Q.LiesOver P := ⟨hP.symm⟩
  have hmax : Q.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal Q P
  have htwo : (2 : 𝓞 F) ∈ Q := by
    have h : (2 : ℤ) ∈ Ideal.under ℤ Q := by rw [hP]; exact Ideal.subset_span (by simp)
    change algebraMap ℤ (𝓞 F) 2 ∈ Q at h
    simpa using h
  have hwq : w = Q := hw.eq_of_le hmax.ne_top (by rw [he]; exact bot_le)
  rw [← hwq, he, Ideal.mem_bot] at htwo
  norm_num at htwo

end Q484.JointCrystal

