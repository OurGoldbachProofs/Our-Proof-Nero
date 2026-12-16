import Q484.Height.AlgebraicPeriod
import Q484.Height.WeierstrassAdele

namespace Q484.Height
open WeierstrassCurve.Affine
noncomputable section

variable {K : Type*} [Field K] (W : WeierstrassCurve.Affine K)
    (L : Type*) [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
    (exp : ℂ →+ Point ((W.baseChange L).baseChange ℂ)) (Λ : ℤ × ℤ →+ ℂ)
    (hexp : Function.Surjective exp) (hinj : Function.Injective Λ)
    (exactness : ∀ v, exp v = 0 ↔ ∃ z, Λ z = v)
    (ha : ∀ N : ℕ, N ≠ 0 → Nat.card (killedBy N (Point (W.baseChange L))) = N ^ 2)

def periodVector (i : Fin 2) : ℤ × ℤ := if i = 0 then (1,0) else (0,1)

private theorem periodTower_scalar (l : Nat.Primes) (n : ℕ) (x : ℂ) :
    l.val • (((l.val ^ (n+1+1) : ℕ) : ℚ)⁻¹ • x) =
      ((l.val ^ (n+1) : ℕ) : ℚ)⁻¹ • x := by
  have hp : (l.val : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr l.property.ne_zero
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, pow_succ l.val (n+1),
    Nat.cast_mul, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hp, one_mul]

/-- Simultaneous Tate lifts of the two integral periods. -/
def periodTower : adelicTate (Fin 2) (Point (W.baseChange L)) := by
  let t (l : Nat.Primes) (n : ℕ) := algebraicPeriod W L exp Λ hexp hinj exactness
    (l.val ^ (n+1)) (pow_ne_zero _ l.property.ne_zero)
    (ha _ (pow_ne_zero _ l.property.ne_zero))
  refine ⟨fun l n i => (t l n (periodVector i)).val, ?_⟩
  intro l i
  constructor
  · have ht : l.val ^ (0+1) • (t l 0 (periodVector i)).val = 0 :=
      (t l 0 (periodVector i)).property
    simpa only [zero_add, pow_one] using ht
  · intro n
    apply complexPointEmbedding_injective W L
    unfold t
    rw [map_nsmul, algebraicPeriod_complex, algebraicPeriod_complex, ← map_nsmul,
      periodTower_scalar]

theorem periodTower_level (l : Nat.Primes) (n : ℕ) (i : Fin 2) :
    (periodTower W L exp Λ hexp hinj exactness ha).val l n i =
      (algebraicPeriod W L exp Λ hexp hinj exactness (l.val ^ (n+1))
        (pow_ne_zero _ l.property.ne_zero) (ha _ (pow_ne_zero _ l.property.ne_zero))
        (periodVector i)).val := rfl

theorem periodTower_complex (l : Nat.Primes) (n : ℕ) (i : Fin 2) :
    complexPointEmbedding W L ((periodTower W L exp Λ hexp hinj exactness ha).val l n i) =
      exp (((l.val ^ (n+1) : ℕ) : ℚ)⁻¹ • Λ (periodVector i)) := by
  rw [periodTower_level, algebraicPeriod_complex]

theorem periodTower_fst (l : Nat.Primes) :
    (periodTower W L exp Λ hexp hinj exactness ha).val l 0 0 =
      (algebraicPeriod W L exp Λ hexp hinj exactness l.val l.property.ne_zero
        (ha _ l.property.ne_zero) (1,0)).val := by
  apply complexPointEmbedding_injective W L
  rw [periodTower_complex, algebraicPeriod_complex, zero_add, pow_one]
  rfl

theorem periodTower_snd (l : Nat.Primes) :
    (periodTower W L exp Λ hexp hinj exactness ha).val l 0 1 =
      (algebraicPeriod W L exp Λ hexp hinj exactness l.val l.property.ne_zero
        (ha _ l.property.ne_zero) (0,1)).val := by
  apply complexPointEmbedding_injective W L
  rw [periodTower_complex, algebraicPeriod_complex, zero_add, pow_one]
  rfl

end
end Q484.Height
