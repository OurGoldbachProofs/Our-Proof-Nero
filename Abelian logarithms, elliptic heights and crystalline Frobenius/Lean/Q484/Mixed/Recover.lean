import Q484.Mixed.Readout

namespace Q484.Mixed
open Q484.Main

theorem recover_normalized_logs {K F I J T : Type} [Field K] [Field F] [CharZero F]
    [Fintype I] [DecidableEq I] [Fintype T] [DecidableEq T]
    (C : Type) [Field C] [CharZero C] [Algebra C F]
    [Algebra.IsAlgebraic ℚ C] [IsScalarTower ℚ C F]
    (x : I → F) (j : J ↪ I) (a : T → Kˣ)
    (logp : Kˣ →* Multiplicative F) (u : Kˣ) (hlog : logp u = 1)
    (e k : ℕ) (he : 0 < e) (hk : 0 < k) (v : T → ℤ)
    {τ : ℂ} (hτ : τ ≠ 0) (Ψ : Matrix I I ℂ) (b : I ⊕ T → ℂ)
    (levels : HasGridLevels
      (Sum.elim (fun i => (e * k) • x i)
        (fun i => (logp ((a i ^ e / u ^ v i) ^ k)).toAdd))
      τ (τ • period (T := T) Ψ τ⁻¹) b) :
    AlgebraicIndependent C (Sum.elim (x ∘ j) (fun i => (logp (a i)).toAdd)) := by
  apply read_mixed_levels C x (fun i => (logp (a i)).toAdd) j ((e * k : ℕ) : ℚ)
    (by exact_mod_cast (Nat.mul_pos he hk).ne') hτ Ψ b
  have eq : (fun i => (((e * k : ℕ) : ℚ) : F) *
      Sum.elim x (fun i => (logp (a i)).toAdd) i) =
      Sum.elim (fun i => (e * k) • x i)
        (fun i => (logp ((a i ^ e / u ^ v i) ^ k)).toAdd) := by
    funext i
    rcases i with i | i
    · simp [nsmul_eq_mul]
    · simp only [Sum.elim_inr, map_pow, map_div, map_zpow, hlog, one_zpow, div_one,
        ← pow_mul, Rat.cast_natCast]
      change ((e * k : ℕ) : F) * (logp (a i)).toAdd = (e * k) • (logp (a i)).toAdd
      rw [nsmul_eq_mul]
  rwa [eq]

end Q484.Mixed
