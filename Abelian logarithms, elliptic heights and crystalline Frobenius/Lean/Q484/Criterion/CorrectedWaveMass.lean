import Q484.Criterion.CorrectedMass
import Q484.Local.WaveShear

namespace Q484.Criterion
open NumberField MvPolynomial Q484.Local Q484.Tensor

theorem correctedWaveMass {F I V : Type} [Field F] [NumberField F] [Fintype I] [Fintype V]
    {m s degree c : ℕ} {y X Y A : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (a : InfinitePlace F → ℝ) (ha : ∀ l, a l ≤ A)
    (raw : Fin (m*s) × Bool → ℤ → Matrix I I (MvPolynomial V F))
    (corr : Matrix I I F)
    (hd : ∀ (u : waveDomain m s y) i j, (raw u.1.1 u.1.2 i j).totalDegree ≤ degree)
    (hi : ∀ (l : InfinitePlace F) (u : waveDomain m s y) i j (d : V →₀ ℕ),
      ‖l.embedding ((((raw u.1.1 u.1.2).map (fun q => q.coeff d)) * corr : Matrix I I F) i j)‖ ≤
      (2 : ℝ)^a l + c * (X * ((2 : ℝ)^a l * Y + 1)))
    (π : Equiv.Perm I) (u : waveDomain m s y) (τ : F →ₐ[ℚ] ℂ) (i j : I) :
    let p := (waveShear π (raw u.1.1 u.1.2) * (waveShear π corr).map (C : F →+* MvPolynomial V F) : Matrix I I (MvPolynomial V F)) i j
    p.totalDegree ≤ degree ∧ ∑ d ∈ p.support, ‖τ (p.coeff d)‖ ≤
      ((degree : ℝ) + 1)^Fintype.card V *
        ((2 : ℝ)^A + c * (X * ((2 : ℝ)^A * Y + 1))) := by
  rw [waveShear_polynomial]
  refine correctedProductMass (raw u.1.1 u.1.2) corr degree (hd u) τ
    ((2 : ℝ)^A + c * (X * ((2 : ℝ)^A * Y + 1))) (by positivity) ?_ (π i) (π j)
  intro r t d
  let l := InfinitePlace.mk τ.toRingHom
  refine (hi l u r t d).trans ?_
  have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) (ha l)
  exact add_le_add h (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right h hy) le_rfl) hx) (Nat.cast_nonneg _))

end Q484.Criterion
