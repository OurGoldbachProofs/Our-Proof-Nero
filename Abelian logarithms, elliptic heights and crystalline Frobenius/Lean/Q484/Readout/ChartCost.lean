import Q484.Arch.ChartLetter
import Q484.Smooth.RoundIdeal
import Q484.Readout.PhaseWord

namespace Q484.Readout
open Q484.Smooth Q484.Arch MvPolynomial
open scoped NumberField

variable {F σ Y : Type*} [Field F] [NumberField F]

theorem chartCost (ρ : F →+* ℂ) (i : F) (hi : ρ i = Complex.I)
    (bits : ℕ) (q : MvPolynomial σ F)
    (den : ∀ j, ∃ l n : ℤ, (2 : F)^bits * q.coeff j = (l : F) + (n : F) * i)
    {C H : ℝ} (hH : 0 ≤ H)
    (mass : ∀ τ : F →+* ℂ, (∑ j ∈ q.support, ‖τ (q.coeff j)‖) ≤ C)
    (Z : Matrix Y Y F) (G : (σ →₀ ℕ) → Matrix Y Y F)
    (expansion : ∀ y x, Z y x = ∑ j ∈ q.support, q.coeff j * G j y x)
    (J : Ideal (𝓞 F)) (hd : ∀ j ∈ q.support, ∀ y x, IdealClears J (G j y x))
    (hg : ∀ (τ : F →+* ℂ) j, j ∈ q.support → ∀ y x, ‖τ (G j y x)‖ ≤ H) :
    (∀ y x, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)} * J) (Z y x)) ∧
    ∀ (τ : F →+* ℂ) y x, ‖τ (Z y x)‖ ≤ C * H := by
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
    refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right (mass τ) hH))
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j hj
    rw [map_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left (hg τ j hj y x) (norm_nonneg _)

end Q484.Readout
