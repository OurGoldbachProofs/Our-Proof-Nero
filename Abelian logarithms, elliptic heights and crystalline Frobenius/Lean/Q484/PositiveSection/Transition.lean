import Q484.PositiveSection.Unit
namespace Q484.PositiveSection
open scoped Classical
variable {I : Type} [Fintype I]

noncomputable def allIndices (i : I) : Option {k : I // k ≠ i} ≃ I where
  toFun j := Option.elim j i Subtype.val
  invFun k := if h : k = i then none else some ⟨k,h⟩
  left_inv j := by
    cases j with
    | none => simp [Option.elim]
    | some k => simp [Option.elim,k.property]
  right_inv k := by
    by_cases h : k = i <;> simp [h, Option.elim]

theorem maximal_ratio (i : I) (r : I → ℂ) (hi : r i = 1) :
    ∃ j, r j ≠ 0 ∧ ∀ k, ‖r k / r j‖ ≤ 1 := by
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ (fun k => ‖r k‖)
    ⟨i, Finset.mem_univ _⟩
  have hp : 0 < ‖r j‖ := lt_of_lt_of_le (by rw [hi, norm_one]; exact zero_lt_one)
    (hj i (Finset.mem_univ i))
  refine ⟨j, norm_pos_iff.mp hp, ?_⟩
  intro k
  rw [norm_div, div_le_iff₀ hp, one_mul]
  exact hj k (Finset.mem_univ _)

theorem transition_norm [DecidableEq I] {F B X : Type} [Field F] [Algebra F ℂ] [CommRing B]
    [Algebra F B] [TopologicalSpace X] (i j : I) (b : {k : I // k ≠ i} → B) (φ : B →ₐ[F] ℂ)
    (z : X → {k : I // k ≠ j} → ℂ) (x : X) (r : I → ℂ) (hi : r i = 1)
    (hr : ∀ k, φ (b k) = r k.val) (hj : r j ≠ 0)
    (hz : ∀ k, z x k = r k.val / r j) :
    ‖unitFactor z x * (r j)⁻¹‖ = ‖frame b φ‖ := by
  refine unitFactor_transition z x b φ ((allIndices i).trans (allIndices j).symm) _ ?_
  have hs (k : I) : Option.elim ((allIndices j).symm k) 1 (z x) = r k / r j := by
    by_cases he : k = j
    · simp [allIndices, he, Option.elim, div_self hj]
    · simp [allIndices, he, Option.elim, hz]
  intro k
  rw [Equiv.trans_apply, hs]
  cases k with
  | none => simp [allIndices, Option.elim, hi, mul_comm]
  | some k => simp [allIndices, Option.elim, hr, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]
end Q484.PositiveSection


