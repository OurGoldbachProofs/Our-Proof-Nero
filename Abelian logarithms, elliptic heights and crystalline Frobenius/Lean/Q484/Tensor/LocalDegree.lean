import Mathlib

namespace Q484.Tensor
open Module
variable {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι]
  {E : Type*} [AddCommGroup E] [Module ℚ_[p] E]
  {R : Type*} [AddCommGroup R] [Module ℤ_[p] R]
  {V : Type*} [AddCommGroup V] [Module (ZMod p) V]

/-- Normalize a nonzero relation by its coefficient of largest absolute value. -/
theorem padic_lift_independent_of_relation (inc : R →+ E) (hinj : Function.Injective inc)
    (y : ι → V)
    (hinc : ∀ (c : ℤ_[p]) x, inc (c • x) = (c : ℚ_[p]) • inc x)
    (x : ι → R) (hred : ∀ c : ι → ℤ_[p], (∑ i, c i • x i) = 0 → (∑ i, PadicInt.toZMod (c i) • y i) = 0)
    (hi : LinearIndependent (ZMod p) y) :
    LinearIndependent ℚ_[p] (fun i => inc (x i)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  by_contra hne
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ (fun t => ‖a t‖)
    ⟨i, Finset.mem_univ i⟩
  have hp : 0 < ‖a j‖ := (norm_pos_iff.mpr hne).trans_le (hj i (Finset.mem_univ i))
  let c : ι → ℤ_[p] := fun t => ⟨a t / a j, by
    change ‖a t / a j‖ ≤ 1
    rw [norm_div, div_le_iff₀ hp, one_mul]
    exact hj t (Finset.mem_univ t)⟩
  have hc : c j = 1 := Subtype.ext (div_self (norm_pos_iff.mp hp))
  have hz : ∑ t, c t • x t = 0 := by
    apply hinj
    rw [map_sum, map_zero]
    simp_rw [hinc]
    change ∑ t, (a t / a j) • inc (x t) = 0
    simp_rw [div_eq_inv_mul, mul_smul, ← Finset.smul_sum, ha, smul_zero]
  have hr := hred c hz
  have h := Fintype.linearIndependent_iff.mp hi (fun t => PadicInt.toZMod (c t)) hr j
  simp [hc] at h

theorem padic_lift_independent (inc : R →+ E) (hinj : Function.Injective inc)
    (red : R →+ V)
    (hinc : ∀ (c : ℤ_[p]) x, inc (c • x) = (c : ℚ_[p]) • inc x)
    (hred : ∀ (c : ℤ_[p]) x, red (c • x) = PadicInt.toZMod c • red x)
    (x : ι → R) (hi : LinearIndependent (ZMod p) (fun i => red (x i))) :
    LinearIndependent ℚ_[p] (fun i => inc (x i)) := by
  refine padic_lift_independent_of_relation inc hinj _ hinc x ?_ hi
  intro c hc
  have hr := congrArg red hc
  rw [map_sum, map_zero] at hr
  simp_rw [hred] at hr
  exact hr

theorem local_lift_degree [FiniteDimensional ℚ_[p] E] [FiniteDimensional (ZMod p) V]
    (inc : R →+ E) (hinj : Function.Injective inc) (red : R →+ V)
    (hsur : Function.Surjective red)
    (hinc : ∀ (c : ℤ_[p]) x, inc (c • x) = (c : ℚ_[p]) • inc x)
    (hred : ∀ (c : ℤ_[p]) x, red (c • x) = PadicInt.toZMod c • red x) :
    finrank (ZMod p) V ≤ finrank ℚ_[p] E := by
  let b := Module.finBasis (ZMod p) V
  choose x hx using fun i => hsur (b i)
  have hi : LinearIndependent (ZMod p) (fun i => red (x i)) := by
    simp_rw [hx]
    exact b.linearIndependent
  simpa using (padic_lift_independent inc hinj red hinc hred x hi).fintype_card_le_finrank

section
variable {A O : Type*} [CommRing A] [CommRing O] [Algebra ℤ_[p] O]

theorem padic_scalar_mod (c : ℤ_[p]) (y : O) :
    ((PadicInt.toZMod c).val : O) * y - c • y ∈ Ideal.span {(p : O)} := by
  have h : ((PadicInt.toZMod c).val : ℤ_[p]) - c ∈
      RingHom.ker (PadicInt.toZMod : ℤ_[p] →+* ZMod p) := by
    rw [RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
  rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at h
  obtain ⟨u, hu⟩ := h
  rw [Ideal.mem_span_singleton, Algebra.smul_def, ← sub_mul]
  use algebraMap ℤ_[p] O u * y
  have he := congrArg (algebraMap ℤ_[p] O) hu
  rw [map_sub, map_natCast, map_mul, map_natCast] at he
  rw [he, mul_assoc]

theorem integral_relation_reduction (j : A →+* O) (q : A →+ V)
    (hker : ∀ a, j a ∈ Ideal.span {(p : O)} → q a = 0)
    (x : ι → A) (c : ι → ℤ_[p]) (hc : ∑ i, c i • j (x i) = 0) :
    ∑ i, PadicInt.toZMod (c i) • q (x i) = 0 := by
  let n := fun i => (PadicInt.toZMod (c i)).val
  have h := hker (∑ i, n i • x i) (by
    rw [map_sum]
    simp only [nsmul_eq_mul, map_mul, map_natCast]
    rw [← sub_zero (∑ i, (n i : O) * j (x i)), ← hc, ← Finset.sum_sub_distrib]
    exact Ideal.sum_mem _ fun i _ => padic_scalar_mod (c i) (j (x i)))
  rw [map_sum] at h
  simpa only [map_nsmul, n, ← Nat.cast_smul_eq_nsmul (R := ZMod p),
    ZMod.natCast_zmod_val] using h

theorem degree_from_integral_quotient [FiniteDimensional ℚ_[p] E]
    [FiniteDimensional (ZMod p) V] (inc : O →+ E)
    (hinj : Function.Injective inc)
    (hinc : ∀ (c : ℤ_[p]) x, inc (c • x) = (c : ℚ_[p]) • inc x)
    (j : A →+* O) (q : A →+ V) (hq : Function.Surjective q)
    (hker : ∀ a, j a ∈ Ideal.span {(p : O)} → q a = 0) :
    finrank (ZMod p) V ≤ finrank ℚ_[p] E := by
  let b := Module.finBasis (ZMod p) V
  choose x hx using fun i => hq (b i)
  have hi : LinearIndependent (ZMod p) (fun i => q (x i)) := by
    simp_rw [hx]
    exact b.linearIndependent
  have h := padic_lift_independent_of_relation inc hinj _ hinc
    (fun i => j (x i)) (integral_relation_reduction j q hker x) hi
  simpa using h.fintype_card_le_finrank

end

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum

theorem completion_p_mem_power {K : Type*} [Field K] [NumberField K] {p : ℕ}
    (v : HeightOneSpectrum (𝓞 K)) (e : ℕ) (hp : (p : 𝓞 K) ∈ v.asIdeal ^ e)
    (a : 𝓞 K) (ha : algebraMap (𝓞 K) (v.adicCompletionIntegers K) a ∈
      Ideal.span {(p : v.adicCompletionIntegers K)}) : a ∈ v.asIdeal ^ e := by
  rw [Ideal.mem_span_singleton] at ha
  obtain ⟨y, hy⟩ := ha
  have hv (x : 𝓞 K) :
      Valued.v ((algebraMap (𝓞 K) (v.adicCompletionIntegers K) x : v.adicCompletionIntegers K) :
        v.adicCompletion K) = v.intValuation x := by
    exact (valuedAdicCompletion_eq_valuation (R := 𝓞 K) (K := K) (v := v) x).trans (valuation_of_algebraMap (K := K) v x)
  rw [← intValuation_le_pow_iff_mem, ← hv a, hy]
  rw [← intValuation_le_pow_iff_mem, ← hv (p : 𝓞 K), map_natCast] at hp
  change Valued.v (((p : v.adicCompletionIntegers K) : v.adicCompletion K) *
    (y : v.adicCompletion K)) ≤ _
  rw [map_mul]
  exact (mul_le_of_le_one_right zero_le (show Valued.v (y : v.adicCompletion K) ≤ 1 from y.property)).trans hp

end Q484.Tensor
