import Q473Plus.Effect.TableTransfer

namespace Q473Plus.Effect.RankTables
open Matrix
variable {R : Type*} [Ring R] {k : ℕ}

def gramProduct (G : Matrix (Fin k) (Fin k) ℤ) (T : ProductTable k) : ProductTable k :=
  fun t l i => ∑ p, ∑ q, G.adjugate p i * G.adjugate q t * T q l p

theorem gram_scale (b : Fin k → R) (j : R →+ (Fin k → ℤ))
    (G : Matrix (Fin k) (Fin k) ℤ) (col : ∀ i p, G i p = j (b p) i)
    (z : Fin k → ℤ) :
    j (∑ p, (G.adjugate *ᵥ z) p • b p) = G.det • z := by
  rw [map_sum]
  simp only [map_zsmul]
  calc
    _ = G *ᵥ (G.adjugate *ᵥ z) := by
      funext i
      simp only [Finset.sum_apply,Pi.smul_apply]
      simp only [zsmul_eq_mul,Int.cast_id,Matrix.mulVec,dotProduct]
      apply Finset.sum_congr rfl
      intro p _
      rw [col i p,mul_comm]
    _ = _ := by rw [mulVec_mulVec,Matrix.mul_adjugate,smul_mulVec,one_mulVec]

theorem gram_contains (b : Fin k → R) (j : R →+ (Fin k → ℤ))
    (G : Matrix (Fin k) (Fin k) ℤ) (col : ∀ i p, G i p = j (b p) i)
    (z : Fin k → ℤ) : G.det.natAbs • z ∈ j.range := by
  refine ⟨G.det.sign • ∑ p, (G.adjugate *ᵥ z) p • b p,?_⟩
  rw [map_zsmul,gram_scale b j G col,← mul_smul,Int.sign_mul_self,natCast_zsmul]

theorem product_expand (G : Matrix (Fin k) (Fin k) ℤ) (T : ProductTable k)
    (x y : Fin k → ℤ) (l : Fin k) :
    productVector (gramProduct G T) x y l =
      ∑ p, ∑ q, (G.adjugate *ᵥ x) p * (G.adjugate *ᵥ y) q * T q l p := by
  have swap (f : Fin k → Fin k → Fin k → Fin k → ℤ) :
      (∑ i, ∑ t, ∑ p, ∑ q, f i t p q) = ∑ p, ∑ q, ∑ i, ∑ t, f i t p q := by
    conv_lhs =>
      enter [2,i]
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p _
    conv_lhs =>
      enter [2,i]
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  simp only [productVector,gramProduct,Matrix.mulVec,dotProduct]
  simp only [Finset.sum_mul,Finset.mul_sum]
  rw [swap]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  conv_rhs => rw [Finset.sum_comm]

  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro t _
  ring

end Q473Plus.Effect.RankTables




