import Q484.Signed.SigmaChartCoefficients

namespace Q484.Signed

variable {K U V : Type*} [Field K] [Field U] [Field V] [Algebra K U] [Algebra K V]

theorem sigma_scaled_extension (F : U →ₐ[K] V) (δ : Derivation K U U)
    (D : Derivation K V V) (l : V) (x y : U)
    (gen : IntermediateField.adjoin K ({x,y} : Set U) = ⊤)
    (hx : D (F x) = l * F (δ x)) (hy : D (F y) = l * F (δ y)) (z : U) :
    D (F z) = l * F (δ z) := by
  have hz : z ∈ IntermediateField.adjoin K ({x,y} : Set U) := by rw [gen]; trivial
  induction hz using IntermediateField.adjoin_induction with
  | mem a ha =>
    rcases Set.mem_insert_iff.mp ha with h | h
    · exact h.symm ▸ hx
    · rw [Set.mem_singleton_iff.mp h]
      exact hy
  | algebraMap a =>
    rw [F.commutes, Derivation.map_algebraMap, Derivation.map_algebraMap, map_zero, mul_zero]
  | add a b _ _ ha hb => rw [map_add F, map_add D, ha, hb, map_add δ, map_add F, mul_add]
  | mul a b _ _ ha hb =>
    rw [map_mul F, Derivation.leibniz, ha, hb, Derivation.leibniz]
    simp only [smul_eq_mul, map_add, map_mul]
    ring
  | inv a _ ha =>
    rw [map_inv₀, Derivation.leibniz_inv, ha, Derivation.leibniz_inv]
    simp only [smul_eq_mul, map_mul, map_neg, map_pow, map_inv₀]
    ring

end Q484.Signed
