import Q484.Signed.SigmaLaurentDerivation
namespace Q484.Signed

variable {K U : Type*} [Field K] [Field U] [Algebra K U]

theorem sigma_derivation_extend (F : U →ₐ[K] LaurentSeries K) (δ : Derivation K U U)
    (D : Derivation K (LaurentSeries K) (LaurentSeries K)) (x y : U)
    (gen : IntermediateField.adjoin K ({x,y} : Set U) = ⊤)
    (hx : D (F x) = F (δ x)) (hy : D (F y) = F (δ y)) (z : U) :
    D (F z) = F (δ z) := by
  have hz : z ∈ IntermediateField.adjoin K ({x,y} : Set U) := by rw [gen]; trivial
  induction hz using IntermediateField.adjoin_induction with
  | mem a ha =>
    rcases Set.mem_insert_iff.mp ha with h | h
    · exact h.symm ▸ hx
    · rw [Set.mem_singleton_iff.mp h]
      exact hy
  | algebraMap a =>
    rw [F.commutes, Derivation.map_algebraMap, Derivation.map_algebraMap, map_zero]
  | add a b _ _ ha hb => rw [map_add F, map_add D, ha, hb, map_add δ, map_add F]
  | mul a b _ _ ha hb =>
    rw [map_mul F, Derivation.leibniz, ha, hb, Derivation.leibniz]
    simp only [smul_eq_mul, map_add, map_mul]
  | inv a _ ha =>
    rw [map_inv₀, Derivation.leibniz_inv, ha, Derivation.leibniz_inv]
    simp only [smul_eq_mul, map_mul, map_neg, map_pow, map_inv₀]

theorem sigma_chart_coefficients (F : U →ₐ[K] LaurentSeries K) (δ : Derivation K U U)
    (x y : U) (a b : K)
    (gen : IntermediateField.adjoin K ({x,y} : Set U) = ⊤)
    (dx : δ x = 2*y) (dy : δ y = 3*x^2 + 2*algebraMap K U a*x + algebraMap K U b)
    (hx : sigmaLaurentD K (F x) = 2*F y)
    (hy : sigmaLaurentD K (F y) = 3*(F x)^2 +
      2*algebraMap K (LaurentSeries K) a*F x + algebraMap K (LaurentSeries K) b)
    (z : U) (j : ℤ) : (F (δ z)).coeff (j-1) = (j : K) * (F z).coeff j := by
  have hx' : sigmaLaurentD K (F x) = F (δ x) := by rw [hx, dx, map_mul, map_ofNat]
  have hy' : sigmaLaurentD K (F y) = F (δ y) := by
    simp only [hy, dy, map_add, map_mul, map_pow, map_ofNat, F.commutes]
  rw [← sigma_derivation_extend F δ (sigmaLaurentD K) x y gen hx' hy' z]
  exact sigmaLaurentD_coeff _ _

end Q484.Signed
