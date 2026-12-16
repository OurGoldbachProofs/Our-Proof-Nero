import Q484.Division.Receive

namespace Q484.Quant
open NumberField IsDedekindDomain Q484.Division

/-- The same rational prime power works at every prolongation. -/
theorem station_prime_power {Base : Type} [Field Base] [NumberField Base]
    (F : Type) [Field F] [NumberField F] [Algebra Base F]
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
    (n : ℕ) (P : ℝ) (hn : (n : ℝ) * Real.logb 2 p ≤ P) :
    let e := fun v : Ideal (𝓞 F) => place.ramificationIdx' v * n
    let b := fun _ : ↥(primesOverFinset place (𝓞 F)) => (p : 𝓞 F)^n
    (∀ v, b v ∈ v.val ^ e v.val) ∧
    ∀ v, 1 ≤ ‖algebraMap F (receiveField F p place v)
      (algebraMap (𝓞 F) F (b v))‖ * (2 : ℝ)^P := by
  intro e b
  constructor
  · intro v
    have hp := (Ideal.mem_of_liesOver place (Ideal.span {(p : ℤ)}) (p : ℤ)).mp
      (Ideal.mem_span_singleton_self _)
    rw [map_natCast] at hp
    have hm : Ideal.map (algebraMap (𝓞 Base) (𝓞 F)) place ≤
        v.val ^ place.ramificationIdx' v.val := Ideal.le_pow_ramificationIdx'
    have hx := hm (Ideal.mem_map_of_mem (algebraMap (𝓞 Base) (𝓞 F)) hp)
    rw [map_natCast] at hx
    unfold e b
    rw [pow_mul]
    exact Ideal.pow_mem_pow hx n
  · intro v
    have hp0 : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
    have hpow : (p : ℝ)^n ≤ (2 : ℝ)^P := by
      calc
        _ = ((2 : ℝ)^Real.logb 2 p)^n := by
          rw [Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hp0]
        _ = (2 : ℝ)^((n : ℝ) * Real.logb 2 p) := by
          rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hn
    unfold b
    rw [map_pow, map_natCast, map_pow, norm_pow, receive_norm, inv_pow]
    exact (le_inv_mul_iff₀ (pow_pos hp0 n)).mpr (by simpa using hpow)

end Q484.Quant
