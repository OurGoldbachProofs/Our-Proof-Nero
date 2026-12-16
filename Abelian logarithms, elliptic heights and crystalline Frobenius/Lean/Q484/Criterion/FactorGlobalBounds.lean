import Q484.Criterion.FactorMass

namespace Q484.Criterion
open Q484.Local NumberField MvPolynomial Q484.Smooth Q484.Tensor IsDedekindDomain
open scoped NumberField

theorem factorGlobalBounds {F V I W Ξ : Type} [Field F] [NumberField F] [Fintype V]
    (P : W → Ξ → Matrix I I (MvPolynomial V F)) (H : ℝ) (degree : ℕ)
    (a : InfinitePlace F → ℝ) (c : ℕ) (X Y Z A : ℝ)
    (henv : jointEnvelope (K := F) (fun z => ∃ w u i j d, (P w u i j).coeff d = z) H)
    (hd : ∀ w u i j, (P w u i j).totalDegree ≤ degree)
    (hinf : ∀ (l : InfinitePlace F) w u i j d, ‖l.embedding ((P w u i j).coeff d)‖ ≤
      ((2:ℝ)^a l + c * (X * ((2:ℝ)^a l * Y + 1))) + Z)
    (hx : 0 ≤ X) (hy : 0 ≤ Y) (ha : ∀ l, a l ≤ A) :
    let B := ((2:ℝ)^A + c * (X * ((2:ℝ)^A * Y + 1))) + Z
    ∃ J : Ideal (𝓞 F), J ≠ ⊥ ∧ normalizedLogNorm J ≤ H ∧
    (∀ w u i j d, IdealClears J ((P w u i j).coeff d)) ∧
    (∀ (τ : F →ₐ[ℚ] ℂ) w u i j d, ‖τ ((P w u i j).coeff d)‖ ≤ B) ∧
    ∀ (τ : F →+* ℂ) w u i j,
      (∑ d ∈ (P w u i j).support, ‖τ ((P w u i j).coeff d)‖) ≤
        ((degree:ℝ)+1)^Fintype.card V * B := by
  intro B
  let b := fun l => ((2:ℝ)^a l + c * (X * ((2:ℝ)^a l * Y + 1))) + Z
  have hm : ∀ l, b l ≤ B := by
    intro l
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) (ha l)
    exact add_le_add (add_le_add h (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right h hy) le_rfl) hx)
      (by positivity))) le_rfl
  obtain ⟨J,hJ,hcost,hclear⟩ := henv.ideal
  exact ⟨J,hJ,hcost,fun w u i j d => hclear _ ⟨w,u,i,j,d,rfl⟩,
    factorCoeffBound P b B hinf hm, factorMass P degree hd b B hinf hm⟩

end Q484.Criterion

