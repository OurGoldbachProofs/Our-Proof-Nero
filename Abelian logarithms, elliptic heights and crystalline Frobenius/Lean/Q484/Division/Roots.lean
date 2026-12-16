import Mathlib

namespace Q484.Division

open NumberField Polynomial

/-- The geometric series for a root congruent to one reduces to its length. -/
theorem root_congruent_one {R : Type*} [CommRing R] [IsDomain R] {N : ℕ}
    (P : Ideal R) (hN : (N : R) ∉ P) (u : R) (hu : u ^ N = 1)
    (h : Ideal.Quotient.mk P u = 1) : u = 1 := by
  by_contra hn
  have he := geom_sum_mul u N
  rw [hu, sub_self] at he
  have hs := (mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr hn)
  have hm := congrArg (Ideal.Quotient.mk P) hs
  apply hN
  apply (Ideal.Quotient.eq_zero_iff_mem).mp
  simpa [map_sum, map_pow, h] using hm

/-- Prime-to-residue-characteristic roots of unity in the division field
are fixed by inertia. The argument works for an arbitrary ideal avoiding N. -/
theorem inertia_fix_nth_roots {K L : Type*} [Field K] [Field L] [NumberField L]
    [Algebra K L] {N : ℕ} (P : Ideal (𝓞 L)) (hN : (N : 𝓞 L) ∉ P)
    (σ : L ≃ₐ[K] L) (hσ : ∀ x : 𝓞 L, σ • x - x ∈ P)
    (z : L) (hz : z ^ N = 1) : σ z = z := by
  have hn : N ≠ 0 := by
    rintro rfl
    exact hN (by simp)
  have hi : IsIntegral ℤ z := by
    refine ⟨X ^ N - 1, monic_X_pow_sub_C 1 hn, ?_⟩
    simp only [eval₂_one, eval₂_X_pow, eval₂_sub, hz, sub_self]
  let x : 𝓞 L := ⟨z, hi⟩
  have hx : x ^ N = 1 := by
    apply RingOfIntegers.ext
    change algebraMap (𝓞 L) L (x ^ N) = algebraMap (𝓞 L) L 1
    rw [map_pow, map_one]
    exact hz
  have hx' : x * x ^ (N - 1) = 1 := by
    rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hn), hx]
  have ht : (σ • x) ^ N = 1 := by
    change (MulSemiringAction.toRingHom (L ≃ₐ[K] L) (𝓞 L) σ x) ^ N = 1
    rw [← map_pow, hx, map_one]
  have hc : Ideal.Quotient.mk P (σ • x) = Ideal.Quotient.mk P x :=
    (Ideal.Quotient.eq).mpr (hσ x)
  have he : σ • x * x ^ (N - 1) = 1 := by
    apply root_congruent_one P hN
    · rw [mul_pow, ht, ← pow_mul, Nat.mul_comm, pow_mul, hx, one_pow, one_mul]
    · rw [map_mul, hc, ← map_mul, hx', map_one]
  have hf : σ • x = x := by
    calc
      σ • x = σ • x * (x * x ^ (N - 1)) := by rw [hx', mul_one]
      _ = x * (σ • x * x ^ (N - 1)) := mul_left_comm _ _ _
      _ = x := by rw [he, mul_one]
  exact congrArg (fun a : 𝓞 L => (a : L)) hf

end Q484.Division
