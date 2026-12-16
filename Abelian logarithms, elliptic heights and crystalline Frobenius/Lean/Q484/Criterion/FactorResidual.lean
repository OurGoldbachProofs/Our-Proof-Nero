import Q484.Local.WaveShear

namespace Q484.Criterion
open Q484.Local MvPolynomial

theorem factorResidual {Ξ I V F K : Type} [Fintype I] [Field F] [NormedField K]
    (ultra : ∀ x y : K, ‖x+y‖ ≤ max ‖x‖ ‖y‖) (σ : F →+* K) (x : V → K)
    (π : Equiv.Perm I) (raw : Ξ → Matrix I I (MvPolynomial V F)) (l : Ξ)
    (corr : Matrix I I F) (original : Matrix I I K) {δ M R : ℝ}
    (he : ∀ i j, ‖(original - ((waveShear π (raw l)).map (MvPolynomial.map σ)).map
      (eval x)) i j‖ ≤ δ)
    (ho : ∀ i j, ‖original i j‖ ≤ M) (hc : ∀ i j, ‖σ (corr i j)‖ ≤ R) :
    let B : Matrix I I (MvPolynomial V F) := raw l * corr.map C
    let Z := original * (waveShear π corr).map σ
    (∀ i j, ‖(Z - ((waveShear π B).map (MvPolynomial.map σ)).map (eval x)) i j‖ ≤
      δ * max 1 R) ∧ (∀ i j, ‖Z i j‖ ≤ M * max 1 R) := by
  classical
  intro B Z
  have bound (A : Matrix I I K) (b : ℝ) (ha : ∀ i j, ‖A i j‖ ≤ b) (i j : I) :
      ‖(A * (waveShear π corr).map σ) i j‖ ≤ b * max 1 R := by
    have hb := (norm_nonneg _).trans (ha i j)
    have hr : 0 ≤ max (1 : ℝ) R := zero_le_one.trans (le_max_left _ _)
    rw [Matrix.mul_apply]
    induction (Finset.univ : Finset I) using Finset.induction_on with
    | empty => simpa using mul_nonneg hb hr
    | @insert k s hk ih =>
      rw [Finset.sum_insert hk]
      refine (ultra _ _).trans (max_le ?_ ih)
      rw [norm_mul]
      exact mul_le_mul (ha i k) ((hc (π k) (π j)).trans (le_max_right _ _))
        (norm_nonneg _) hb
  have hB : ((waveShear π B).map (MvPolynomial.map σ)).map (eval x) =
      ((waveShear π (raw l)).map (MvPolynomial.map σ)).map (eval x) *
        (waveShear π corr).map σ := by
    unfold B
    rw [← waveShear_polynomial]
    ext i j
    simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul, MvPolynomial.map_C,
      eval_C]
  refine ⟨?_, bound original M ho⟩
  unfold Z
  rw [hB, ← Matrix.sub_mul]
  exact bound _ δ he

end Q484.Criterion
