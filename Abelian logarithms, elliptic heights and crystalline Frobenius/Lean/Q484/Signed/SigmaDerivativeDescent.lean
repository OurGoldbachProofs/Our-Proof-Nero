import Q484.Signed.SigmaChartCoefficients

namespace Q484.Signed

variable {K U : Type*} [Field K] [Field U] [Algebra K U]
  (F : Subfield K) [Algebra F U]

theorem sigma_derivative_descent (δ : Derivation K U U) (x y : U)
    (hx : δ x ∈ IntermediateField.adjoin F ({x,y} : Set U))
    (hy : δ y ∈ IntermediateField.adjoin F ({x,y} : Set U))
    (z : U) (hz : z ∈ IntermediateField.adjoin F ({x,y} : Set U))
    (hF : ∀ a : F, algebraMap F U a = algebraMap K U a.val := by intro a; rfl) :
    δ z ∈ IntermediateField.adjoin F ({x,y} : Set U) := by
  induction hz using IntermediateField.adjoin_induction with
  | mem a ha =>
    rcases Set.mem_insert_iff.mp ha with h | h
    · rw [h]
      exact hx
    · rw [Set.mem_singleton_iff.mp h]
      exact hy
  | algebraMap a =>
    rw [hF a, Derivation.map_algebraMap]
    exact zero_mem _
  | add a b _ _ ha hb =>
    rw [map_add]
    exact add_mem ha hb
  | mul a b ma mb ha hb =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem ma hb) (mul_mem mb ha)
  | inv a ma ha =>
    rw [Derivation.leibniz_inv, smul_eq_mul]
    repeat' first | assumption | apply mul_mem | apply neg_mem | apply inv_mem | apply pow_mem

omit [Algebra K U] in
theorem sigma_adjoin_algebraic (x y : U)
    (hy : IsAlgebraic (IntermediateField.adjoin F ({x} : Set U)) y)
    (z : U) (hz : z ∈ IntermediateField.adjoin F ({x,y} : Set U)) :
    IsAlgebraic (IntermediateField.adjoin F ({x} : Set U)) z := by
  let B := IntermediateField.adjoin F ({x} : Set U)
  have base (a : U) (ha : a ∈ B) : IsAlgebraic B a :=
    isAlgebraic_algebraMap (⟨a,ha⟩ : B)
  induction hz using IntermediateField.adjoin_induction with
  | mem a ha =>
    rcases Set.mem_insert_iff.mp ha with h | h
    · rw [h]
      exact base x (IntermediateField.subset_adjoin F _ (Set.mem_singleton x))
    · rw [Set.mem_singleton_iff.mp h]
      exact hy
  | algebraMap a => exact base _ (B.algebraMap_mem a)
  | add a b _ _ ha hb => exact ha.add hb
  | mul a b _ _ ha hb => exact ha.mul hb
  | inv a _ ha => exact ha.inv

end Q484.Signed
