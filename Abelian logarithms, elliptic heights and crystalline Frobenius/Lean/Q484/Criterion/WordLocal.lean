import Q484.Division.Receive
import Q484.Tensor.UniformWave
import Q484.Local.ReceivingCorrection

namespace Q484.Criterion
open NumberField Q484.Tensor Q484.Division

variable {F I S : Type} [Field F] [Fintype I] [DecidableEq I]

theorem wordLocal {K : Type} [NormedField K] [IsUltrametricDist K]
    (σ : F →+* K) (Z : S → Matrix I I F) (m₁ : ℝ)
    (hz : ∀ a i j, ‖σ (Z a i j)‖ ≤ (2 : ℝ)^m₁)
    (w : List S) (i j : I) :
    ‖σ ((w.map Z).prod i j)‖ ≤ (2 : ℝ)^((w.length : ℝ) * m₁) := by
  induction w generalizing i with
  | nil =>
    simp only [List.map_nil, List.prod_nil, Matrix.one_apply, List.length_nil,
      Nat.cast_zero, zero_mul, Real.rpow_zero]
    split <;> simp
  | cons a w ih =>
    rw [List.map_cons, List.prod_cons, Matrix.mul_apply, map_sum,
      List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
      add_comm _ m₁, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    apply Q484.Local.receiving_sum IsUltrametricDist.norm_add_le_max _ (by positivity)
    intro k
    rw [map_mul, norm_mul]
    exact mul_le_mul (hz a i k) (ih k) (norm_nonneg _) (by positivity)

variable [NumberField F] {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]

theorem wordLocalWave (p : ℕ) [Fact p.Prime]
    (place : Ideal (𝓞 Base)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    (m₀ s₀ : ℕ) (y : ℝ) (Z : S → Matrix I I F)
    (w : Fin (m₀*s₀) × Bool → ℤ → List S)
    (len : ℕ) (m₁ m : ℝ) (hm₁ : 0 ≤ m₁) (hcost : len * m₁ ≤ m)
    (hlen : ∀ u : waveDomain m₀ s₀ y, (w u.1.1 u.1.2).length ≤ len)
    (hz : ∀ v a i j, ‖algebraMap F (receiveField F p place v) (Z a i j)‖ ≤ (2 : ℝ)^m₁) :
    ∀ v (u : waveDomain m₀ s₀ y) i j,
      ‖algebraMap F (receiveField F p place v) (((w u.1.1 u.1.2).map Z).prod i j)‖ ≤
        (2 : ℝ)^m := by
  intro v u i j
  refine (wordLocal (algebraMap F (receiveField F p place v)) Z m₁ (hz v)
    (w u.1.1 u.1.2) i j).trans ?_
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hlen u)) hm₁).trans hcost)

end Q484.Criterion
