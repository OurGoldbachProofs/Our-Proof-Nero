import Mathlib

open scoped NNReal
namespace Q484.Projection
variable {F σ : Type} [Field F] [Algebra F ℂ]

private theorem commonGrowth {ι α : Type*} [Finite ι] (f : ι → α → ℝ)
    (P : ℝ → α → Prop)
    (h : ∀ i, ∃ C : ℝ, 1 ≤ C ∧ ∃ d : ℕ, ∀ r : ℝ, 1 ≤ r →
      ∀ x, P r x → f i x ≤ C * r ^ d) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ d : ℕ, ∀ r : ℝ, 1 ≤ r →
      ∀ x, P r x → ∀ i, f i x ≤ C * r ^ d := by
  classical
  let _ := Fintype.ofFinite ι
  choose C hC d hd using h
  refine ⟨1 + ∑ i, C i, le_add_of_nonneg_right (Finset.sum_nonneg
    fun i _ => zero_le_one.trans (hC i)), ∑ i, d i, fun r hr x hx i => ?_⟩
  have hi : C i ≤ ∑ j, C j := Finset.single_le_sum
    (f := C) (fun j _ => zero_le_one.trans (hC j)) (Finset.mem_univ i)
  have hj : d i ≤ ∑ j, d j := Finset.single_le_sum
    (f := d) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
  exact (hd i r hr x hx).trans (mul_le_mul (hi.trans (le_add_of_nonneg_left zero_le_one))
    (pow_le_pow_right₀ hr hj) (pow_nonneg (zero_le_one.trans hr) _) (by linarith [hC i]))

private theorem mvGrowth (p : MvPolynomial σ F) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ d : ℕ, ∀ r : ℝ, 1 ≤ r → ∀ φ : MvPolynomial σ F →ₐ[F] ℂ,
      (∀ i, ‖φ (MvPolynomial.X i)‖ ≤ r) → ‖φ p‖ ≤ C * r ^ d := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨max 1 ‖algebraMap F ℂ a‖, le_max_left _ _, 0, fun r _ φ _ => ?_⟩
    change ‖φ (algebraMap F (MvPolynomial σ F) a)‖ ≤ _
    rw [φ.commutes, pow_zero, mul_one]
    exact le_max_right _ _
  | add p q hp hq =>
    obtain ⟨C, hc, d, hd⟩ := hp
    obtain ⟨D, he, e, hf⟩ := hq
    refine ⟨C + D, by linarith, max d e, fun r hr φ h => ?_⟩
    rw [map_add, add_mul]
    exact (norm_add_le _ _).trans (add_le_add
      ((hd r hr φ h).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hr (le_max_left _ _)) (by linarith)))
      ((hf r hr φ h).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hr (le_max_right _ _)) (by linarith))))
  | mul_X p i hp =>
    obtain ⟨C, hc, d, hd⟩ := hp
    refine ⟨C, hc, d + 1, fun r hr φ h => ?_⟩
    rw [map_mul, norm_mul, pow_succ, ← mul_assoc]
    exact mul_le_mul (hd r hr φ h) (h i) (norm_nonneg _) ((norm_nonneg _).trans (hd r hr φ h))

private theorem rootGrowth (p : Polynomial (MvPolynomial σ F)) (hp : p.Monic) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ d : ℕ, ∀ r : ℝ, 1 ≤ r → ∀ φ : MvPolynomial σ F →ₐ[F] ℂ,
      (∀ i, ‖φ (MvPolynomial.X i)‖ ≤ r) → ∀ z : ℂ,
      (p.map φ.toRingHom).IsRoot z → ‖z‖ ≤ C * r ^ d := by
  obtain ⟨C, hc, d, hd⟩ := commonGrowth
    (fun (i : Fin p.natDegree) (φ : MvPolynomial σ F →ₐ[F] ℂ) => ‖φ (p.coeff i)‖)
    (fun r φ => ∀ i, ‖φ (MvPolynomial.X i)‖ ≤ r) (fun i => mvGrowth (p.coeff i))
  refine ⟨C + 1, by linarith, d, fun r hr φ h z hz => ?_⟩
  let M : ℝ≥0 := ⟨C * r ^ d, mul_nonneg (by linarith) (pow_nonneg (by linarith) _)⟩
  have hm : (p.map φ.toRingHom).cauchyBound ≤ M + 1 := by
    rw [Polynomial.cauchyBound, (hp.map φ.toRingHom).leadingCoeff, nnNorm_one, div_one]
    refine add_le_add ?_ le_rfl
    apply Finset.sup_le
    intro i hi
    have hi' : i < p.natDegree := (Finset.mem_range.mp hi).trans_le Polynomial.natDegree_map_le
    rw [Polynomial.coeff_map]
    exact NNReal.coe_le_coe.mp (hd r hr φ h ⟨i, hi'⟩)
  have hh : ‖z‖₊ ≤ M + 1 := (hz.norm_lt_cauchyBound (hp.map φ.toRingHom).ne_zero).le.trans hm
  have hh' : ‖z‖ ≤ C * r ^ d + 1 := by
    exact NNReal.coe_le_coe.mpr hh
  rw [add_mul, one_mul]
  exact hh'.trans (add_le_add le_rfl (one_le_pow₀ hr))

variable (B : Type) [CommRing B] [Algebra F B] [Algebra (MvPolynomial σ F) B]
    [IsScalarTower F (MvPolynomial σ F) B] [Module.Finite (MvPolynomial σ F) B]

theorem polynomialGrowth {ι : Type*} [Finite ι] (b : ι → B) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ d : ℕ, ∀ r : ℝ, 1 ≤ r → ∀ φ : B →ₐ[F] ℂ,
      (∀ i, ‖φ (algebraMap (MvPolynomial σ F) B (MvPolynomial.X i))‖ ≤ r) →
      ∀ j, ‖φ (b j)‖ ≤ C * r ^ d := by
  apply commonGrowth (fun j (φ : B →ₐ[F] ℂ) => ‖φ (b j)‖)
  intro j
  obtain ⟨p, hp, h⟩ := Algebra.IsIntegral.isIntegral (R := MvPolynomial σ F) (b j)
  obtain ⟨C, hc, d, hd⟩ := rootGrowth p hp
  refine ⟨C, hc, d, fun r hr φ hφ => hd r hr
    (φ.comp (IsScalarTower.toAlgHom F (MvPolynomial σ F) B)) hφ (φ (b j)) ?_⟩
  change (p.map (φ.toRingHom.comp (algebraMap (MvPolynomial σ F) B))).eval (φ.toRingHom (b j)) = 0
  rw [← Polynomial.map_map, Polynomial.eval_map_apply, Polynomial.eval_map]
  rw [h, map_zero]

end Q484.Projection
