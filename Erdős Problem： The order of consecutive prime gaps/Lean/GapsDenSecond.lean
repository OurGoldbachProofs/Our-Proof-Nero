import GapsDenFiber
namespace Gaps.Density
open Finset
theorem second_bound {N K y : ℕ} {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hl : 0 < Real.log N) (hy : (y:ℝ) ≤ Real.log N)
    (S : Finset (Finset ℕ)) (A : Finset ℕ → ℝ) (w : Finset ℕ → ℕ → ℝ)
    (hS : ∀ H ∈ S, H ∈ (range (y+1)).powersetCard K)
    (pos : ∀ U, 0 ≤ A U)
    (mean : ∀ d ≤ 2*K, ∑ U ∈ (range (y+1)).powersetCard d, A U ≤ D * (y:ℝ)^d)
    (overlap : ∀ H ∈ S, ∀ H' ∈ S, ∑ n ∈ Ioc N (2*N), w H n * w H' n ≤
      C * N * A (H ∪ H') / Real.log N ^ (H ∪ H').card) :
    ∑ n ∈ Ioc N (2*N), (∑ H ∈ S, w H n)^2 ≤ ((2*K+1:ℕ):ℝ) * 3^(2*K) * C * D * N := by
  let T := (range (y+1)).powerset.filter fun U => U.card ≤ 2*K
  let f := fun U : Finset ℕ => C * N * A U / Real.log N ^ U.card
  have sub (p) (hp : p ∈ S ×ˢ S) : p.1 ∪ p.2 ∈ T := by
    obtain ⟨a,b⟩ := mem_product.mp hp
    obtain ⟨sa,ca⟩ := mem_powersetCard.mp (hS _ a)
    obtain ⟨sb,cb⟩ := mem_powersetCard.mp (hS _ b)
    refine mem_filter.mpr ⟨mem_powerset.mpr (union_subset sa sb), ?_⟩
    exact (card_union_le _ _).trans (by rw [ca,cb,two_mul])
  have hf (U) (_ : U ∈ T) : 0 ≤ f U := by
    unfold f
    have := pos U
    positivity
  have aa : ∀ U ∈ T, U.card ∈ range (2*K+1) := fun U hu =>
    mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hu).2)
  calc
    _ = ∑ p ∈ S ×ˢ S, ∑ n ∈ Ioc N (2*N), w p.1 n * w p.2 n := by
      rw [sum_comm (s := S ×ˢ S)]
      apply sum_congr rfl
      intro n _
      rw [sq, sum_mul_sum, sum_product]
    _ ≤ ∑ p ∈ S ×ˢ S, f (p.1 ∪ p.2) := sum_le_sum fun p hp =>
      overlap _ (mem_product.mp hp).1 _ (mem_product.mp hp).2
    _ ≤ ∑ U ∈ T, (3:ℝ)^U.card * f U := union_sum _ _ _ hf sub
    _ ≤ ∑ _d ∈ range (2*K+1), (3:ℝ)^(2*K) * C * D * N := by
      rw [← sum_fiberwise_of_maps_to (g := Finset.card) aa]
      apply sum_le_sum
      intro d hd
      have le := Nat.le_of_lt_succ (mem_range.mp hd)
      have ht : T.filter (fun U => U.card = d) = (range (y+1)).powersetCard d := by
        ext U
        simp only [T, mem_filter, mem_powerset, mem_powersetCard]
        exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.symm ▸ le⟩,h.2⟩⟩
      rw [ht]
      calc
        _ = (3:ℝ)^d * (C * N * (∑ U ∈ (range (y+1)).powersetCard d, A U) / Real.log N^d) := by
          rw [mul_sum, sum_div, mul_sum]
          apply sum_congr rfl
          intro U hU
          unfold f
          rw [(mem_powersetCard.mp hU).2]
        _ ≤ (3:ℝ)^(2*K) * (C * N * (D * Real.log N ^ d) / Real.log N^d) := by
          have e := (mean d le).trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (Nat.cast_nonneg y) hy d) hD)
          have e' := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) le
          have h0 := sum_nonneg (s := (range (y+1)).powersetCard d) (fun U _ => pos U)
          gcongr
        _ = _ := by field_simp
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]; ring
#print axioms second_bound
end Gaps.Density
