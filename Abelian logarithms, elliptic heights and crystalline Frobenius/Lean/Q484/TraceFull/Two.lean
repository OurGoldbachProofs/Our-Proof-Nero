import Q484.Quant.SmallResidual

namespace Q484.TraceFull
open scoped NumberField

theorem two_norm {F : Type} [Field F] [NumberField F]
    (p q : ℕ) [Fact p.Prime] (places : Finset (Ideal (𝓞 F)))
    (K : ↥places → Type) [∀ v, NormedField (K v)] (embed : ∀ v, F →+* K v)
    (hover : ∀ v ∈ places, v.LiesOver (Ideal.span {(p : ℤ)}))
    (hnorm : ∀ v, ‖embed v (p : F)‖ = (p : ℝ)⁻¹)
    (hunit : ∀ v, ∀ z : 𝓞 F, z ∉ v.val → ‖embed v (algebraMap (𝓞 F) F z)‖ = 1) :
    ∀ v, (2 : ℝ) ^ (-(q : ℝ)) ≤ ‖embed v ((2 : F) ^ q)‖ := by
  intro v
  apply Q484.Quant.small_two_norm
  by_cases h : p = 2
  · have he := hnorm v
    rw [h, Nat.cast_ofNat, Nat.cast_ofNat, map_ofNat] at he
    exact he.ge
  have hn : (2 : 𝓞 F) ∉ v.val := by
    intro hm
    have hm' : (2 : ℤ) ∈ Ideal.span {(p : ℤ)} := by
      rw [(hover v.val v.property).1]
      change algebraMap ℤ (𝓞 F) 2 ∈ v.val
      simpa using hm
    have hd : (p : ℤ) ∣ 2 := Ideal.mem_span_singleton.mp hm'
    have hd' : p ∣ 2 := by exact_mod_cast hd
    exact h ((Nat.dvd_prime Nat.prime_two).mp hd' |>.resolve_left
      (Fact.out : p.Prime).ne_one)
  have he := hunit v 2 hn
  rw [map_ofNat, map_ofNat] at he
  rw [he]
  norm_num

end Q484.TraceFull
