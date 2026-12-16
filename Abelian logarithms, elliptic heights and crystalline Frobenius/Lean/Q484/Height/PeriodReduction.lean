import Q484.Height.AlgebraicPeriod

namespace Q484.Height
open WeierstrassCurve.Affine
noncomputable section

variable {K : Type*} [Field K] (W : WeierstrassCurve.Affine K)
    (L : Type*) [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
    (exp : ℂ →+ Point ((W.baseChange L).baseChange ℂ)) (Λ : ℤ × ℤ →+ ℂ)
    (hexp : Function.Surjective exp) (hinj : Function.Injective Λ)
    (exactness : ∀ v, exp v = 0 ↔ ∃ z, Λ z = v)
    (N : ℕ) (hn : N ≠ 0)
    (ha : Nat.card (killedBy N (Point (W.baseChange L))) = N ^ 2)
    (p : ℕ) (hp : p ≠ 0)
    (hb : Nat.card (killedBy p (Point (W.baseChange L))) = p ^ 2)
    (h : p ∣ N)

def algebraicBettiBasis : killedBy N (Point (W.baseChange L)) ≃+ ZMod N × ZMod N :=
  bettiBasis N (algebraicPeriod W L exp Λ hexp hinj exactness N hn ha)
    (algebraicPeriod_surjective W L exp Λ hexp hinj exactness N hn ha)
    (algebraicPeriod_ker W L exp Λ hexp hinj exactness N hn ha)

include h in
theorem algebraicPeriod_reduce (w : ℤ × ℤ) :
    (N / p) • (algebraicPeriod W L exp Λ hexp hinj exactness N hn ha w).val =
      (algebraicPeriod W L exp Λ hexp hinj exactness p hp hb w).val := by
  apply complexPointEmbedding_injective W L
  rw [map_nsmul, algebraicPeriod_complex, algebraicPeriod_complex, ← map_nsmul,
    ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
  have e : (p : ℚ) * ((N / p : ℕ) : ℚ) = (N : ℚ) := by
    rw [← Nat.cast_mul, Nat.mul_div_cancel' h]
  have a : ((N / p : ℕ) : ℚ) * (N : ℚ)⁻¹ = (p : ℚ)⁻¹ := by
    apply mul_left_cancel₀ (Nat.cast_ne_zero (R := ℚ) |>.mpr hp)
    rw [← mul_assoc, e, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn),
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hp)]
  rw [a]

theorem algebraicBettiBasis_reduce (z : killedBy N (Point (W.baseChange L)))
    (y : killedBy p (Point (W.baseChange L))) (hy : (N / p) • z.val = y.val) :
    algebraicBettiBasis W L exp Λ hexp hinj exactness p hp hb y =
      (ZMod.castHom h (ZMod p) (algebraicBettiBasis W L exp Λ hexp hinj exactness N hn ha z).1,
       ZMod.castHom h (ZMod p) (algebraicBettiBasis W L exp Λ hexp hinj exactness N hn ha z).2) := by
  obtain ⟨w,rfl⟩ := algebraicPeriod_surjective W L exp Λ hexp hinj exactness N hn ha z
  have ey : y = algebraicPeriod W L exp Λ hexp hinj exactness p hp hb w :=
    Subtype.ext (hy.symm.trans
      (algebraicPeriod_reduce W L exp Λ hexp hinj exactness N hn ha p hp hb h w))
  unfold algebraicBettiBasis
  rw [ey, bettiBasis_apply, bettiBasis_apply]
  simp only [map_intCast]

end
end Q484.Height
