import Q484.Mixed.ClosureField
import Q484.Division.LocalRing
import Q484.Division.MarkedPlace

namespace Q484.Mixed
open NumberField IsDedekindDomain

variable {K F L : Type*} [Field K] [Field F] [NumberField F]
  [NormedField L] [Algebra K F] [Algebra K L]

theorem closureField_compatible (σ : F →ₐ[K] L) (v : HeightOneSpectrum (𝓞 F))
    (h : ∀ x : F, ‖σ x‖ ≤ 1 → v.valuation F x ≤ 1) :
    letI := (closureFieldMap σ).toAlgebra
    ∀ x : F, ‖algebraMap F (closureField σ) x‖ ≤ 1 → v.valuation F x ≤ 1 :=
  fun x hx => h x hx

theorem compatible_of_residue (σ : F →ₐ[K] L) (v : HeightOneSpectrum (𝓞 F))
    (hs : ∀ a : 𝓞 F, ‖σ (a : F)‖ < 1 ↔ a ∈ v.asIdeal)
    (x : F) (hx : ‖σ x‖ ≤ 1) : v.valuation F x ≤ 1 := by
  by_contra! h
  have ht : v.valuation F x⁻¹ < 1 := by
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ h
  obtain ⟨u, hu, y, hy⟩ := (Division.valuation_le_one_iff_denominator v x⁻¹).mp ht.le
  have hym : y ∈ v.asIdeal := by
    rw [← v.valuation_lt_one_iff_mem (K := F)]
    change v.valuation F (algebraMap (𝓞 F) F y) < 1
    rw [← hy, map_mul,
      v.valuation_of_algebraMap, (v.intValuation_eq_one_iff_mem_primeCompl u).mpr hu, one_mul]
    exact ht
  have hz : x ≠ 0 := by
    intro e
    simp [e] at h
  have he : (y : F) * x = (u : F) := by
    change algebraMap (𝓞 F) F y * x = algebraMap (𝓞 F) F u
    rw [← hy, mul_assoc, inv_mul_cancel₀ hz, mul_one]
  apply hu
  rw [← hs, ← he, map_mul, norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) hx).trans_lt ((hs y).mpr hym)

variable [NumberField K] [FiniteDimensional K F] [IsAlgClosed L] [IsUltrametricDist L]

theorem exists_compatible_embedding (w : Ideal (𝓞 K))
    (hw : ∀ x ∈ w, ‖algebraMap K L (x : K)‖ < 1)
    (v : HeightOneSpectrum (𝓞 F)) [v.asIdeal.LiesOver w] :
    ∃ σ : F →ₐ[K] L, ∀ x : F, ‖σ x‖ ≤ 1 → v.valuation F x ≤ 1 := by
  classical
  let τ : F →ₐ[K] L := IsAlgClosed.lift
  let I (σ : F →ₐ[K] L) := Division.markedPlace σ.toRingHom
  have hp (σ : F →ₐ[K] L) : (I σ).IsPrime := Division.markedPlace_isPrime _
  have cover (a : 𝓞 F) (ha : a ∈ v.asIdeal) : ∃ σ, a ∈ I σ := by
    by_cases hz : (a : F) = 0
    · exact ⟨τ, show ‖τ (a : F)‖ < 1 by simp [hz]⟩
    let n := NumberField.RingOfIntegers.norm K a
    have hdiv : a ∣ algebraMap (𝓞 K) (𝓞 F) n := by
      let z := algebraMap K F (Algebra.norm K (a : F)) / (a : F)
      have hint : IsIntegral ℤ z := by
        apply (isIntegral_algHom_iff (τ.restrictScalars ℤ) (τ.restrictScalars ℤ).injective).mp
        change IsIntegral ℤ (τ (algebraMap K F (Algebra.norm K (a : F)) / (a : F)))
        rw [map_div₀, τ.commutes, Algebra.norm_eq_prod_embeddings,
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ τ), mul_div_cancel_left₀ _
            ((map_ne_zero τ).mpr hz)]
        exact IsIntegral.prod _ (fun σ _ => (RingOfIntegers.isIntegral_coe a).map (σ.restrictScalars ℤ))
      refine ⟨⟨z, hint⟩, ?_⟩
      apply RingOfIntegers.ext
      change algebraMap K F (Algebra.norm K (a : F)) = (a : F) * z
      exact (mul_div_cancel₀ _ hz).symm
    have hn := hw n ((Ideal.mem_of_liesOver v.asIdeal w n).mpr
      (Ideal.mem_of_dvd _ hdiv ha))
    change ‖algebraMap K L (Algebra.norm K (a : F))‖ < 1 at hn
    rw [Algebra.norm_eq_prod_embeddings, norm_prod] at hn
    by_contra h
    apply hn.not_ge
    exact Finset.one_le_prod₀ fun σ _ => le_of_not_gt fun hσ => h ⟨σ, hσ⟩
  obtain ⟨σ, _, hσ⟩ := (Ideal.subset_union_prime (s := Finset.univ) (f := I)
    (I := v.asIdeal) τ τ (fun i _ _ _ => hp i)).mp (by
      intro a ha
      obtain ⟨σ, hσ⟩ := cover a ha
      exact Set.mem_iUnion₂.mpr ⟨σ, Finset.mem_univ _, hσ⟩)
  have he : v.asIdeal = I σ :=
    Ideal.IsMaximal.eq_of_le v.isMaximal (hp σ).ne_top hσ
  refine ⟨σ, compatible_of_residue σ v ?_⟩
  intro a
  rw [he]
  rfl

theorem exists_marked_embedding (v : HeightOneSpectrum (𝓞 F))
    [v.asIdeal.LiesOver (Division.markedPlace (algebraMap K L))] :
    ∃ σ : F →ₐ[K] L, ∀ x : F, ‖σ x‖ ≤ 1 → v.valuation F x ≤ 1 :=
  exists_compatible_embedding (Division.markedPlace (algebraMap K L)) (fun _ hx => hx) v

end Q484.Mixed


