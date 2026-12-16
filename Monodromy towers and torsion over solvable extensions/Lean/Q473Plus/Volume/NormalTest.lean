import Q473Plus.Volume.PrincipalHeight

namespace Q473Plus.Volume

variable {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R]

theorem denominator_colon (a b t : R) :
    t ∈ (⊥ : Submodule R (R ⧸ Ideal.span ({a} : Set R))).colon
      {Ideal.Quotient.mk (Ideal.span ({a} : Set R)) b} ↔ a ∣ t * b := by
  rw [Submodule.mem_colon_singleton, Submodule.mem_bot, Algebra.smul_def]
  change Ideal.Quotient.mk _ t * Ideal.Quotient.mk _ b = 0 ↔ _
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]

/-- Codimension-one divisibility detects global divisibility in a
Noetherian normal domain. The local witness is a cleared denominator. -/
theorem normal_dvd (a b : R) (ha : a ≠ 0)
    (localDvd : ∀ P : Ideal R, P.IsPrime → P.height ≤ 1 →
      ∃ t ∉ P, a ∣ t * b) : a ∣ b := by
  by_contra hn
  let I := Ideal.span ({a} : Set R)
  have h : Ideal.Quotient.mk I b ≠ 0 :=
    fun he => hn (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp he))
  obtain ⟨P, hp, hle⟩ :=
    exists_le_isAssociatedPrime_of_isNoetherianRing R (Ideal.Quotient.mk I b) h
  obtain ⟨hprime, y, he⟩ := isAssociatedPrime_iff.mp hp
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective y
  have hheight : P.height ≤ 1 := by
    apply denominator_height a c ha P
    intro t
    rw [he]
    exact denominator_colon a c t
  obtain ⟨t, hnot, ht⟩ := localDvd P hprime hheight
  exact hnot (hle ((denominator_colon a b t).mpr ht))

omit [IsNoetherianRing R] [IsIntegrallyClosed R] in
theorem clear_local_denominator (P : Ideal R) [P.IsPrime] (a b : R)
    (h : algebraMap R (Localization.AtPrime P) a ∣
      algebraMap R (Localization.AtPrime P) b) :
    ∃ t ∉ P, a ∣ t * b := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨⟨c, s⟩, hc⟩ := IsLocalization.surj P.primeCompl x
  refine ⟨s.val, s.property, c, ?_⟩
  apply IsLocalization.injective (Localization.AtPrime P) P.primeCompl_le_nonZeroDivisors
  rw [map_mul, map_mul, hx, mul_comm, mul_assoc, hc]

theorem normal_dvd_of_localizations (a b : R) (ha : a ≠ 0)
    (h : ∀ (P : Ideal R) [P.IsPrime], P.height ≤ 1 →
      algebraMap R (Localization.AtPrime P) a ∣ algebraMap R (Localization.AtPrime P) b) :
    a ∣ b := by
  apply normal_dvd a b ha
  intro P hp hheight
  exact clear_local_denominator P a b (h P hheight)

end Q473Plus.Volume
