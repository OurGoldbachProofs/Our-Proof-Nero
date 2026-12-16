import Q484.Smooth.IdealNorm

namespace Q484.AddChange
open NumberField Q484.Smooth

/-- A single denominator for a finite collection of charts, including
the empty collection. The cost is bounded by the sum of the chart costs. -/
theorem global_ideal {X L : Type*} [Fintype X] [Field L] [NumberField L]
    (I : X → Ideal (𝓞 L)) (H : ℝ) (hne : ∀ x, I x ≠ ⊥)
    (hcost : ∀ x, normalizedLogNorm (I x) ≤ H) :
    (∏ x, I x) ≠ ⊥ ∧
      normalizedLogNorm (∏ x, I x) ≤ (Fintype.card X : ℝ) * H ∧
      ∀ x (z : L), IdealClears (I x) z → IdealClears (∏ x, I x) z := by
  classical
  refine ⟨Finset.prod_ne_zero_iff.mpr (fun x _ => hne x), ?_, ?_⟩
  · have he := normalizedLogNorm_prod_pow I Finset.univ 1 (fun x _ => hne x)
    simp only [pow_one, Nat.cast_one, one_mul] at he
    rw [he]
    calc
      _ ≤ ∑ _x : X, H := Finset.sum_le_sum fun x _ => hcost x
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  · intro x z hz
    apply hz.restrict
    rw [← Finset.mul_prod_erase Finset.univ I (Finset.mem_univ x)]
    exact Ideal.mul_le_left

end Q484.AddChange
