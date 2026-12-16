import Q484.Smooth.Array
import Q484.Smooth.TailBudget

namespace Q484.Smooth

theorem powerTail (U : ℕ) (x : ℝ) (hx : 2*((U:ℝ)^400 + 2*U + 2) ≤ x) :
    (2 : ℝ)^(2*U+1) * Real.exp (-x/2) ≤ 1 / (2 : ℝ)^(U^400+1) := by
  apply (le_div_iff₀ (by positivity : (0:ℝ) < 2^(U^400+1))).mpr
  have ht : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  calc
    _ = 2^(2*U+1+(U^400+1)) * Real.exp (-x/2) := by rw [pow_add]; ring
    _ ≤ Real.exp 1 ^ (2*U+1+(U^400+1)) * Real.exp (-x/2) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) ht _) (by positivity)
    _ ≤ 1 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_one_iff]
      push_cast
      linarith

theorem retainedBudget (N s m H U : ℕ) (x : ℝ)
    (hx : 1024 ≤ x) (hu : 2*((U:ℝ)^400 + 2*U + 2) ≤ x)
    (hc : 2^(m*s) * Fintype.card (Fin H × (Fin m → Fin (N / 2^s))) ≤ 2^U)
    (hs : m*s ≤ 2^U) :
    (∑ d : Fin H × (Fin m → Fin (N / 2^s)), ∑ y : Fin (m*s) → Bool,
      ∑ w : Fin (m*s) → Bool, |(∏ j, correctedHalf centeredLength
        (cosineDensity ⌊x^3/2⌋₊) (1/x) (w j) (samplePhase (N := N) d y j)) -
        (if w = y then 1 else 0)|) ≤ 1 / (2 : ℝ)^(U^400+1) := by
  obtain ⟨hn,he⟩ := cosine_tail_budget hx
  have hp : 0 < x := by linarith
  refine (sampleMass N s m H hn (show 0 ≤ 1/x by positivity)).trans ?_
  refine le_trans ?_ (powerTail U x hu)
  refine mul_le_mul ?_ he (by positivity) (by positivity)
  exact_mod_cast (show 2^(m*s+1) * Fintype.card (Fin H × (Fin m → Fin (N / 2^s))) *
      (m*s) ≤ 2^(2*U+1) from by
    rw [two_mul, pow_succ, pow_succ, pow_add]
    refine le_trans ?_ (Nat.mul_le_mul_right 2 (Nat.mul_le_mul hc hs))
    exact le_of_eq (by ring))

end Q484.Smooth

