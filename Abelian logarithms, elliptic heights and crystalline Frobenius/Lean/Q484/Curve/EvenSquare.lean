import Q484.Curve.ClassNumber

namespace Q484.Curve
open scoped WithZero
open IsDedekindDomain

theorem descentPrimeTwo : Prime (2 : DescentIntegers) := by
  refine ⟨by norm_num, ?_, ?_⟩
  · intro hu
    have h := (integerReductionZero 1).mpr hu.dvd
    simp at h
  · intro a b h
    rw [← integerReductionZero, map_mul, mul_eq_zero] at h
    rwa [← integerReductionZero, ← integerReductionZero]

private theorem integralEvenSquare (a : DescentIntegers) (ha : a ≠ 0)
    (h : ∀ v : HeightOneSpectrum DescentIntegers, v.intValuation 2 = 1 →
      Even (WithZero.log (v.intValuation a))) :
    ∃ u : DescentIntegersˣ, ∃ n : ℕ, ∃ y : DescentIntegers,
      a = (u : DescentIntegers) * 2 ^ n * y ^ 2 := by
  let : IsPrincipalIdealRing DescentIntegers := descentPID
  induction a using UniqueFactorizationMonoid.induction_on_coprime with
  | h0 => exact (ha rfl).elim
  | @h1 x hu => exact ⟨hu.unit, 0, 1, by simp⟩
  | @hpr p n hp =>
    by_cases hd : p ∣ 2
    · obtain ⟨u, hu⟩ := ((hp.irreducible.dvd_irreducible_iff_associated
        descentPrimeTwo.irreducible).mp hd).symm
      refine ⟨u ^ n, n, 1, ?_⟩
      rw [← hu, mul_pow, one_pow, mul_one, mul_comm]
      rfl
    let v : HeightOneSpectrum DescentIntegers :=
      ⟨Ideal.span {p}, (Ideal.span_singleton_prime hp.ne_zero).mpr hp,
        by rw [Ne, Ideal.span_singleton_eq_bot]; exact hp.ne_zero⟩
    have hv : v.intValuation 2 = 1 :=
      HeightOneSpectrum.intValuation_eq_one_iff.mpr (fun hm =>
        hd (Ideal.mem_span_singleton.mp hm))
    obtain ⟨k, hk⟩ := h v hv
    have hvp : WithZero.log (v.intValuation p) = -1 := by
      rw [v.intValuation_eq_exp_neg_multiplicity hp.ne_zero, WithZero.log_exp]
      change -(multiplicity (Ideal.span {p}) (Ideal.span {p}) : ℤ) = -1
      rw [multiplicity_self (FiniteMultiplicity.of_prime_left v.prime v.prime.ne_zero)]; norm_num
    rw [map_pow, WithZero.log_pow, hvp, nsmul_eq_mul] at hk
    have hn : n = n / 2 + n / 2 := by omega
    refine ⟨1, 0, p ^ (n / 2), ?_⟩
    simp only [Units.val_one, pow_zero, one_mul, sq, ← pow_add, ← hn]
  | @hcp x y hxy ihx ihy =>
    have hx := left_ne_zero_of_mul ha
    have hy := right_ne_zero_of_mul ha
    have hs (v : HeightOneSpectrum DescentIntegers) (hv : v.intValuation 2 = 1) :
        Even (WithZero.log (v.intValuation x)) ∧ Even (WithZero.log (v.intValuation y)) := by
      have he := h v hv
      rw [map_mul] at he
      by_cases hxm : x ∈ v.asIdeal
      · have hym : y ∉ v.asIdeal := by
          intro hym
          obtain ⟨z, hz⟩ := IsPrincipalIdealRing.principal v.asIdeal
          have hz' : v.asIdeal = Ideal.span {z} := hz
          rw [hz'] at hxm hym
          have hu := hxy (Ideal.mem_span_singleton.mp hxm) (Ideal.mem_span_singleton.mp hym)
          exact v.isPrime.ne_top (hz'.trans (Ideal.span_singleton_eq_top.mpr hu))
        rw [HeightOneSpectrum.intValuation_eq_one_iff.mpr hym, mul_one] at he
        exact ⟨he, by rw [HeightOneSpectrum.intValuation_eq_one_iff.mpr hym,
          WithZero.log_one]; exact ⟨0, by simp⟩⟩
      · rw [HeightOneSpectrum.intValuation_eq_one_iff.mpr hxm, one_mul] at he
        exact ⟨by rw [HeightOneSpectrum.intValuation_eq_one_iff.mpr hxm,
          WithZero.log_one]; exact ⟨0, by simp⟩, he⟩
    obtain ⟨u, n, z, hz⟩ := ihx hx (fun v hv => (hs v hv).1)
    obtain ⟨w, m, t, ht⟩ := ihy hy (fun v hv => (hs v hv).2)
    refine ⟨u*w, n+m, z*t, ?_⟩
    rw [hz, ht, Units.val_mul, pow_add]; ring

theorem evenSquare (x : DescentField) (hx : x ≠ 0)
    (h : ∀ v : Valuation DescentField ℤᵐ⁰, v 2 = 1 → Even (WithZero.log (v x))) :
    ∃ u : DescentIntegersˣ, ∃ n : ℕ, ∃ y : DescentField,
      x = algebraMap DescentIntegers DescentField (u : DescentIntegers) * 2 ^ n * y ^ 2 := by
  obtain ⟨a,b,hb,rfl⟩ := IsFractionRing.div_surjective DescentIntegers x
  have hb0 := nonZeroDivisors.ne_zero hb
  have hb' : algebraMap DescentIntegers DescentField b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hb0
  have ha : a ≠ 0 := by intro he; simp [he] at hx
  have eq : algebraMap DescentIntegers DescentField (a*b) =
      (algebraMap DescentIntegers DescentField a / algebraMap DescentIntegers DescentField b) *
        (algebraMap DescentIntegers DescentField b)^2 := by
    rw [map_mul]; field_simp
  obtain ⟨u,n,z,hz⟩ := integralEvenSquare (a*b) (mul_ne_zero ha hb0) (by
    intro v hv
    have h2 : v.valuation DescentField 2 = 1 := by
      simpa only [map_ofNat] using (v.valuation_of_algebraMap (K := DescentField) 2).trans hv
    rw [← v.valuation_of_algebraMap (K := DescentField)]
    change Even (WithZero.log (v.valuation DescentField (algebraMap DescentIntegers DescentField (a*b))))
    rw [eq, map_mul, map_pow,
      WithZero.log_mul (by simpa using hx) (by simp [hb']), WithZero.log_pow, two_nsmul]
    exact (h _ h2).add ⟨_, rfl⟩)
  refine ⟨u,n,algebraMap DescentIntegers DescentField z / algebraMap DescentIntegers DescentField b, ?_⟩
  rw [hz, map_mul, map_mul, map_pow, map_pow, map_ofNat] at eq
  rw [div_pow, ← mul_div_assoc, eq_div_iff (pow_ne_zero 2 hb')]
  exact eq.symm

end Q484.Curve



