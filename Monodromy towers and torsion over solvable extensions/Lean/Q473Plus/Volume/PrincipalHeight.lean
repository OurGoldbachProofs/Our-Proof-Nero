import Mathlib

namespace Q473Plus.Volume

variable {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R]

/-- A prime denominator of a fraction in a Noetherian normal domain
is minimal over a principal ideal. -/
theorem denominator_height (a b : R) (ha : a ≠ 0)
    (P : Ideal R) [P.IsPrime] (hP : ∀ t : R, t ∈ P ↔ a ∣ t * b) :
    P.height ≤ 1 := by
  let K := FractionRing R
  let x : K := algebraMap R K b / algebraMap R K a
  let M := Submodule.map (Algebra.linearMap R K) P
  have ha' : algebraMap R K a ≠ 0 := IsFractionRing.to_map_eq_zero_iff.not.mpr ha
  have haP : a ∈ P := (hP a).mpr (dvd_mul_right _ _)
  have witness : ∃ t ∈ P, ∃ c : R, t * b = a * c ∧ c ∉ P := by
    by_contra! hn
    have hstable : ∀ y ∈ M, x * y ∈ M := by
      rintro _ ⟨t, ht, rfl⟩
      obtain ⟨c, hc⟩ := (hP t).mp ht
      refine ⟨c, hn t ht c hc, ?_⟩
      change algebraMap R K c = algebraMap R K b / algebraMap R K a * algebraMap R K t
      rw [div_mul_eq_mul_div, eq_div_iff ha', ← map_mul, ← map_mul, mul_comm b t, hc, mul_comm]
    have hint := isIntegral_of_smul_mem_submodule M ?_ ?_ x hstable
    · obtain ⟨c, hc⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hint
      have hdiv : a ∣ b := by
        refine ⟨c, ?_⟩
        apply IsFractionRing.injective R K
        rw [map_mul, hc, mul_comm]
        exact (div_mul_cancel₀ _ ha').symm
      exact P.one_notMem ((hP 1).mpr (by simpa using hdiv))
    · rw [Submodule.ne_bot_iff]
      exact ⟨_, ⟨a, haP, rfl⟩, ha'⟩
    · apply Submodule.FG.map
      exact IsNoetherian.noetherian _
  obtain ⟨t, ht, c, hc, hcn⟩ := witness
  apply Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes (Ideal.span {t}) P
  refine ⟨⟨inferInstance, Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ht)⟩, ?_⟩
  intro Q hQ hle u hu
  obtain ⟨z, hz⟩ := (hP u).mp hu
  have htQ := hQ.2 (Ideal.subset_span (Set.mem_singleton t))
  have he : u * c = t * z := by
    apply mul_left_cancel₀ ha
    rw [mul_left_comm a u, ← hc, mul_left_comm a t, ← hz, mul_left_comm]
  apply (hQ.1.mem_or_mem (show u * c ∈ Q by rw [he, mul_comm]; exact Q.mul_mem_left z htQ)).resolve_right
  exact fun h => hcn (hle h)

end Q473Plus.Volume
