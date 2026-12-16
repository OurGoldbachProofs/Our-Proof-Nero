import Q473Plus.Effect.GramProduct
import Q473Plus.Effect.TableCatalog

namespace Q473Plus.Effect.RankTables
open Matrix CornerTransport
variable {R : Type*} [Ring R] {k : ℕ}

theorem gram_multiplication (b : Fin k → R) (j : R →+ (Fin k → ℤ))
    (inj : Function.Injective j)
    (G : Matrix (Fin k) (Fin k) ℤ) (col : ∀ i p, G i p = j (b p) i)
    (T : ProductTable k) (triple : ∀ q l p, T q l p = j (b p * b q) l)
    (x y : R) :
    productVector (gramProduct G T) (j x) (j y) = (G.det.natAbs ^ 2) • j (x*y) := by
  have expand (u : R) : (∑ p, (G.adjugate *ᵥ j u) p • b p) = G.det • u := by
    apply inj
    rw [gram_scale b j G col,map_zsmul]
  have eq : (∑ p, ∑ q, ((G.adjugate *ᵥ j x) p * (G.adjugate *ᵥ j y) q) •
      (b p * b q)) = (G.det.natAbs ^ 2) • (x * y) := by
    calc
      _ = (∑ p, (G.adjugate *ᵥ j x) p • b p) * (∑ q, (G.adjugate *ᵥ j y) q • b q) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro p _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro q _
        rw [smul_mul_assoc,mul_smul_comm,mul_smul]
      _ = _ := by
        rw [expand,expand,smul_mul_assoc,mul_smul_comm,← mul_smul,← sq,
          ← Int.natAbs_sq, ← Nat.cast_pow, natCast_zsmul]
  have h := congrArg j eq
  simp only [map_sum,map_zsmul,map_nsmul] at h
  rw [← h]
  funext l
  rw [product_expand]
  simp only [Finset.sum_apply,Pi.smul_apply]
  simp only [zsmul_eq_mul,Int.cast_id,triple]

theorem gram_cover (b : Fin k → R) (j : R →+ (Fin k → ℤ))
    (inj : Function.Injective j)
    (G : Matrix (Fin k) (Fin k) ℤ) [NeZero G.det.natAbs]
    (col : ∀ i p, G i p = j (b p) i)
    (T : ProductTable k) (triple : ∀ q l p, T q l p = j (b p * b q) l) :
    ∃ D : Coordinates (1 : R) k, regularCoefficients D ∈
      integralCatalog G.det.natAbs (G.det.natAbs ^ 2) (gramProduct G T) :=
  integral_cover j inj (gram_contains b j G col) _ _ (pow_pos (Nat.pos_of_ne_zero (NeZero.ne G.det.natAbs)) 2)
    (gram_multiplication b j inj G col T triple)

end Q473Plus.Effect.RankTables


