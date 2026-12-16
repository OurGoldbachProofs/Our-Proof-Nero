import Q484.Upper.StreamBounds

namespace Q484.Upper
open Q484.Smooth

theorem maxWaveRadius {n s : ℕ} (x : ℝ)
    (t : Fin (n*s) × Bool) (u : ℤ)
    (hu : |u| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊) :
    u.natAbs ≤ 2^(s-1) * ⌊x^3/2⌋₊ := by
  have hbit : waveBit t < s :=
    ((finProdFinEquiv (m := n) (n := s)).symm t.1).2.isLt
  have hcast : (u.natAbs : ℤ) ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ := by
    simpa using hu
  have hnat : u.natAbs ≤ 2^(waveBit t) * ⌊x^3/2⌋₊ := by exact_mod_cast hcast
  exact hnat.trans (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : waveBit t ≤ s-1)))

/-- At positive dimensions the last bit realizes the scalar endpoint. -/
theorem waveAffineIff {n s : ℕ} (hn : 0 < n) (hs : 0 < s)
    (x : ℝ) (a b : ℕ) (R : ℝ) :
    (∀ t : Fin (n*s) × Bool, ∀ u : ℤ, |u| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
      ((a * u.natAbs + b : ℕ) : ℝ) ≤ R) ↔
    ((a * (2^(s-1) * ⌊x^3/2⌋₊) + b : ℕ) : ℝ) ≤ R := by
  constructor
  · intro h
    let t : Fin (n*s) × Bool :=
      (finProdFinEquiv (⟨0, hn⟩, (⟨s-1, by omega⟩ : Fin s)), false)
    have he : waveBit t = s-1 := by simp [waveBit, t]
    have bound := h t ((2^(s-1) * ⌊x^3/2⌋₊ : ℕ) : ℤ) (by simp [he])
    simpa only [Int.natAbs_natCast] using bound
  · intro h t u hu
    exact (Nat.cast_le.mpr (Nat.add_le_add_right
      (Nat.mul_le_mul_left a (maxWaveRadius x t u hu)) b)).trans h

/-- A scalar test for AssembleActual. The two cardinals are the size
of the label register and of the full passive state, respectively. -/
theorem actualLoss {n s m k N : ℕ} (x ρ : ℝ) (H labels states r : ℕ)
    (radius : ℕ) (hr : 2^(s-1) * ⌊x^3/2⌋₊ ≤ radius)
    (budget : ((H * Fintype.card (Fin n → Fin N) * radius +
      (H * ((labels - Fintype.card (Fin n → Fin N)) * N) +
        k * (states * (2^k * (k*m))) + k * (3 * 2^k) * r * N) : ℕ) : ℝ) ≤ ρ * N) :
    let loss := fun u : ℤ =>
      H * (Fintype.card (Fin n → Fin N) * u.natAbs +
        (labels - Fintype.card (Fin n → Fin N)) * N) +
      k * (states * (2^k * (k*m))) + k * (3 * 2^k) * r * N
    ∀ t : Fin (n*s) × Bool, ∀ u : ℤ, |u| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
      (loss u : ℝ) ≤ ρ * N := by
  intro loss t u hu
  refine le_trans (Nat.cast_le.mpr ?_) budget
  unfold loss
  rw [Nat.mul_add, ← Nat.mul_assoc, Nat.add_assoc, Nat.add_assoc]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ ((maxWaveRadius x t u hu).trans hr))
    (by omega)

theorem actualLossStrict {n s m k N : ℕ} (x ρ : ℝ) (H labels states r : ℕ)
    (hrad : 2^(s-1) * ⌊x^3/2⌋₊ < m^k)
    (budget : ((H * Fintype.card (Fin n → Fin N) * (m^k-1) +
      (H * ((labels - Fintype.card (Fin n → Fin N)) * N) +
        k * (states * (2^k * (k*m))) + k * (3 * 2^k) * r * N) : ℕ) : ℝ) ≤ ρ * N) :
    let loss := fun u : ℤ =>
      H * (Fintype.card (Fin n → Fin N) * u.natAbs +
        (labels - Fintype.card (Fin n → Fin N)) * N) +
      k * (states * (2^k * (k*m))) + k * (3 * 2^k) * r * N
    ∀ t : Fin (n*s) × Bool, ∀ u : ℤ, |u| ≤ (2 : ℤ)^(waveBit t) * ⌊x^3/2⌋₊ →
      (loss u : ℝ) ≤ ρ * N :=
  actualLoss (n := n) (s := s) (m := m) (k := k) (N := N) x ρ H labels states r
    (m^k-1) (by omega) budget

end Q484.Upper
