import GapsDenFiber
open Finset
namespace Gaps.Density

theorem extra_bound {N K y : ℕ} {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hl : 0 < Real.log N) (S : Finset (Finset ℕ)) (A : Finset ℕ → ℝ)
    (w : Finset ℕ → ℕ → ℝ) (hS : ∀ H ∈ S, H ∈ (range (y+1)).powersetCard K)
    (pos : ∀ U, 0 ≤ A U)
    (mean : ∑ U ∈ (range (y+1)).powersetCard (K+1), A U ≤ D * (y:ℝ)^(K+1))
    (extra : ∀ H ∈ S, ∀ t ∈ range (y+1) \ H, ∑ n ∈ Ioc N (2*N),
      (if Nat.Prime (n+t) then w H n else 0) ≤ C * N * A (insert t H) / Real.log N ^ (K+1)) :
    ∑ H ∈ S, ∑ n ∈ Ioc N (2*N), ∑ t ∈ range (y+1) \ H,
      (if Nat.Prime (n+t) then w H n else 0) ≤
      (K+1 : ℝ) * C * D * N * ((y:ℝ)/Real.log N)^(K+1) := by
  let pairs := (S ×ˢ range (y+1)).filter fun p => p.2 ∉ p.1
  have fresh : ∀ p ∈ pairs, p.2 ∉ p.1 := fun p h => (mem_filter.mp h).2
  have sub : ∀ p ∈ pairs, insert p.2 p.1 ∈ (range (y+1)).powersetCard (K+1) := by
    intro p hp
    obtain ⟨h,t⟩ := mem_product.mp (mem_filter.mp hp).1
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp (hS _ h)
    exact mem_powersetCard.mpr ⟨insert_subset_iff.mpr ⟨t,hs⟩,by rw [card_insert_of_notMem
      (fresh p hp),hc]⟩
  calc
    _ ≤ ∑ H ∈ S, ∑ t ∈ range (y+1) \ H, C * N * A (insert t H) / Real.log N ^ (K+1) := by
      refine sum_le_sum fun H hh => ?_
      rw [sum_comm]
      exact sum_le_sum (extra H hh)
    _ = ∑ p ∈ pairs, C * N * A (insert p.2 p.1) / Real.log N ^ (K+1) := by
      unfold pairs
      rw [sum_filter,sum_product]
      refine sum_congr rfl fun H _ => ?_
      rw [← sum_filter]
      congr 1
      ext t
      simp
    _ ≤ ∑ U ∈ (range (y+1)).powersetCard (K+1),
        (U.card:ℝ) * (C * N * A U / Real.log N ^ (K+1)) :=
      insert_sum pairs _ (fun U => C * N * A U / Real.log N ^ (K+1))
        (fun U _ => by have := pos U; positivity) sub fresh
    _ = ((K+1:ℝ)*C*N / Real.log N ^ (K+1)) *
        ∑ U ∈ (range (y+1)).powersetCard (K+1), A U := by
      rw [mul_sum]
      refine sum_congr rfl fun U h => ?_
      rw [(mem_powersetCard.mp h).2]
      push_cast
      ring
    _ ≤ ((K+1:ℝ)*C*N / Real.log N ^ (K+1)) * (D * (y:ℝ)^(K+1)) :=
      mul_le_mul_of_nonneg_left mean (by positivity)
    _ = _ := by rw [div_pow]; ring
#print axioms extra_bound
end Gaps.Density
