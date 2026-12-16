import Q484.Readout.ChartExpansion

namespace Q484.Readout
open Q484.Smooth Q484.Arch MvPolynomial
open scoped NumberField

variable {F σ Y : Type*} [Field F] [NumberField F]

theorem rowChartCost (ρ : F →+* ℂ) (i : F) (hi : ρ i = Complex.I)
    (bits : ℕ) (q : MvPolynomial σ F)
    (den : ∀ j, ∃ l n : ℤ, (2 : F)^bits * q.coeff j = (l : F) + (n : F) * i)
    {C : ℝ} (H : Y → (F →+* ℂ) → ℝ) (hH : ∀ y τ, 0 ≤ H y τ)
    (mass : ∀ τ : F →+* ℂ, (∑ j ∈ q.support, ‖τ (q.coeff j)‖) ≤ C)
    (Z : Matrix Y Y F) (G : (σ →₀ ℕ) → Matrix Y Y F)
    (expansion : ∀ y x, Z y x = ∑ j ∈ q.support, q.coeff j * G j y x)
    (J : Y → Ideal (𝓞 F)) (hd : ∀ j ∈ q.support, ∀ y x, IdealClears (J y) (G j y x))
    (hg : ∀ (τ : F →+* ℂ) j, j ∈ q.support → ∀ y x, ‖τ (G j y x)‖ ≤ H y τ) :
    (∀ y x, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)} * J y) (Z y x)) ∧
    ∀ (τ : F →+* ℂ) y x, ‖τ (Z y x)‖ ≤ C * H y τ := by
  constructor
  · intro y x
    rw [expansion]
    apply IdealClears.sum
    intro j hj
    refine IdealClears.mul (idealClears_natCast ?_) (hd j hj y x)
    obtain ⟨l,n,he⟩ := den j
    rw [Nat.cast_pow, Nat.cast_ofNat, he]
    let S := (integralClosure ℤ F).toSubring
    have hz (k : ℤ) : (k : F) ∈ S := by
      have h : k • (1 : F) ∈ S := S.toAddSubgroup.zsmul_mem S.one_mem k
      rwa [zsmul_eq_mul, mul_one] at h
    exact S.add_mem (hz l) (S.mul_mem (hz n) (gaussianUnit_integral ρ i hi))
  · intro τ y x
    rw [expansion, map_sum]
    refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right (mass τ) (hH y τ)))
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j hj
    rw [map_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left (hg τ j hj y x) (norm_nonneg _)

/-- The coefficient is indexed by the column, which on the support is
the inverse image of the row label under the permutation. -/
theorem shiftedJet_rowChartCost {X : Type*} [DecidableEq X] {d : ℕ}
    (S : Finset (Fin d → ℕ)) (e : Y ≃ X × ↥S) (p : Equiv.Perm X)
    (G : X → (σ →₀ ℕ) → (Fin d → ℕ) → F)
    (ρ : F →+* ℂ) (i : F) (hi : ρ i = Complex.I)
    (bits : ℕ) (q : MvPolynomial σ F)
    (den : ∀ j, ∃ l n : ℤ, (2 : F)^bits * q.coeff j = (l : F) + (n : F) * i)
    {C : ℝ} (H : Y → (F →+* ℂ) → ℝ) (hH : ∀ y τ, 0 ≤ H y τ)
    (mass : ∀ τ : F →+* ℂ, (∑ j ∈ q.support, ‖τ (q.coeff j)‖) ≤ C)
    (J : Y → Ideal (𝓞 F))
    (hd : ∀ j ∈ q.support, ∀ y (l : ↥S), l.val ≤ (e y).2.val →
      IdealClears (J y) (G (p.symm (e y).1) j ((e y).2.val - l.val)))
    (hg : ∀ (τ : F →+* ℂ) j, j ∈ q.support → ∀ y (l : ↥S), l.val ≤ (e y).2.val →
      ‖τ (G (p.symm (e y).1) j ((e y).2.val - l.val))‖ ≤ H y τ) :
    let Z := shiftedJet S e p (fun t k => ∑ j ∈ q.support, q.coeff j * G t j k)
    (∀ y x, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)} * J y) (Z y x)) ∧
    ∀ (τ : F →+* ℂ) y x, ‖τ (Z y x)‖ ≤ C * H y τ := by
  intro Z
  refine rowChartCost ρ i hi bits q den H hH mass Z
    (fun j => shiftedJet S e p (fun t => G t j)) (chartExpansion S e p G q) J ?_ ?_
  · intro j hj y x
    rw [shiftedJet, Matrix.of_apply]
    split
    · next h => simpa only [h.1, Equiv.symm_apply_apply] using hd j hj y (e x).2 h.2
    · exact fun _ _ => ⟨0, by simp⟩
  · intro τ j hj y x
    rw [shiftedJet, Matrix.of_apply]
    split
    · next h => simpa only [h.1, Equiv.symm_apply_apply] using hg τ j hj y (e x).2 h.2
    · simpa only [map_zero, norm_zero] using hH y τ

end Q484.Readout
