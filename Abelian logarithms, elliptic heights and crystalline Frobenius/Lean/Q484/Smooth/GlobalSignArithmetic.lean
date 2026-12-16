import Q484.Smooth.GlobalSignedResidue

namespace Q484.Smooth

variable {K ι σ : Type*} [Field K] {N : ℕ} [NeZero N]

theorem globalSignRoot_pow (τ : K →+* ℂ) (ζ' : K)
    (hζ' : τ ζ' = ZMod.stdAddChar (1 : ZMod N)) (s : ℤ) :
    (ζ' ^ s) ^ N = 1 := by
  have hp (n : ℕ) : ZMod.stdAddChar (n : ZMod N) =
      ZMod.stdAddChar (1 : ZMod N) ^ n := by
    induction n with
    | zero => simp [AddChar.map_zero_eq_one]
    | succ n ih => rw [Nat.cast_succ, AddChar.map_add_eq_mul, ih, pow_succ]
  have hN : ζ' ^ N = 1 := by
    apply τ.injective
    rw [map_pow, hζ', ← hp N, ZMod.natCast_self, AddChar.map_zero_eq_one, map_one]
  rw [← zpow_natCast, ← zpow_mul, mul_comm s, zpow_mul, zpow_natCast, hN, one_zpow]

theorem globalSignArithmetic (τ : K →+* ℂ) (ζ' : K)
    (hζ' : τ ζ' = ZMod.stdAddChar (1 : ZMod N)) (s : ℤ) (hs : s = 1 ∨ s = -1)
    (v : ι → σ → K) (E : Matrix ι σ ℂ) (hv : ∀ i j, τ (v i j) = E i j)
    (den : ℕ) (hden : ∀ i j, (den : K) * v i j ∈ (integralClosure ℤ K).toSubring)
    {bound : ℝ} (hall : ∀ ψ : K →+* ℂ, ∀ i j, ‖ψ (v i j)‖ ≤ bound) :
    (ζ' ^ s) ^ N = 1 ∧
    (∀ i j, τ ((s : K) * v i j) = ((s : ℂ) • E) i j) ∧
    (∀ i j, (den : K) * ((s : K) * v i j) ∈ (integralClosure ℤ K).toSubring) ∧
    (∀ ψ : K →+* ℂ, ∀ i j, ‖ψ ((s : K) * v i j)‖ ≤ bound) := by
  refine ⟨globalSignRoot_pow τ ζ' hζ' s, ?_, ?_, ?_⟩
  · intro i j
    rw [map_mul, map_intCast, hv, Matrix.smul_apply, smul_eq_mul]
  · intro i j
    rcases hs with rfl | rfl
    · simpa only [Int.cast_one, one_mul] using hden i j
    · simpa only [Int.cast_neg, Int.cast_one, neg_one_mul, mul_neg] using
        (integralClosure ℤ K).toSubring.neg_mem (hden i j)
  · intro ψ i j
    rcases hs with rfl | rfl <;> simpa using hall ψ i j

end Q484.Smooth
