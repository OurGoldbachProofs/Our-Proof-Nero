import Q484.Signed.PrimaryPresentation

namespace Q484.Signed

/-- The entire p-primary component can be kept as a finite product of
the actual cyclic Λ-modules. Its integral exponent is the sum of the
exponents in this specified elementary decomposition. -/
theorem primaryCyclicPresentation {p : ℕ} [Fact p.Prime] {ι : Type*}
    [Fintype ι] (n : ι → ℕ)
    {M : Type*} [AddCommGroup M] [Module ℤ_[p] M]
    (E : Module.End ℤ_[p] M)
    (e : M ≃+ (∀ i, PowerSeries ℤ_[p] ⧸
      Ideal.span {((p : PowerSeries ℤ_[p]) ^ n i)})) :
    IntegralPresentation (E.baseChange ℚ_[p]) (PowerSeries.C (p : ℤ_[p]) ^ ∑ i, n i) := by
  apply primaryPresentation
  intro x
  refine ⟨∑ i, n i, e.injective ?_⟩
  rw [map_nsmul, map_zero]
  funext i
  change p ^ (∑ j, n j) • e x i = 0
  have hle : n i ≤ ∑ j, n j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
  rw [hk, pow_add, mul_comm, mul_smul]
  suffices h : p ^ n i • e x i = 0 by rw [h, smul_zero]
  let J : Ideal (PowerSeries ℤ_[p]) := Ideal.span {(p : PowerSeries ℤ_[p]) ^ n i}
  have hz : Ideal.Quotient.mk J ((p : PowerSeries ℤ_[p]) ^ n i) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  rw [map_pow, map_natCast] at hz
  rw [nsmul_eq_mul, Nat.cast_pow, hz, zero_mul]

end Q484.Signed
