import Q484.Signed.KummerLocalRestriction

namespace Q484.Signed
variable {D L : Type*} [Group D] [AddCommGroup L] [DistribMulAction D L]

/-- Outside p, division modulo primary torsion in the fixed group converts
a geometric coboundary into a coboundary with primary torsion coefficients. -/
theorem cyclotomic_away_primary (p : ℕ) (b : D → L)
    (n : ℕ) (bound : ∀ g, p^n • b g = 0)
    (divide : ∀ x : L, (∀ g : D, g • x = x) → ∃ y : L,
      (∀ g : D, g • y = y) ∧ ∃ k : ℕ, p^k • (p^n • y - x) = 0) :
    (∃ x : L, ∀ g : D, b g = g • x - x) ↔
    ∃ z : galoisPrimary p L, ∀ g : D, b g = g • z.val - z.val := by
  constructor
  · rintro ⟨x,hx⟩
    have fixed (g : D) : g • (p^n • x) = p^n • x := by
      have eq := bound g
      rw [hx,smul_sub,smul_comm (p^n) g] at eq
      exact sub_eq_zero.mp eq
    obtain ⟨y,hy,k,hk⟩ := divide _ fixed
    have hz : x-y ∈ galoisPrimary p L := by
      refine ⟨k+n,?_⟩
      rw [pow_add,mul_smul,smul_sub,← neg_sub,smul_neg,hk,neg_zero]
    refine ⟨⟨x-y,hz⟩,fun g => ?_⟩
    change b g = g • (x-y) - (x-y)
    rw [hx,smul_sub,hy]
    abel
  · rintro ⟨z,hz⟩
    exact ⟨z.val,hz⟩

end Q484.Signed
