import Q484.ExtensionsFull.CommonDenArch

namespace Q484.ExtensionsFull
open Q484.Smooth Q484.Criterion Q484.Tensor MvPolynomial
set_option maxHeartbeats 1800000

theorem commonArchLetters {F I J V Ξ : Type} [Field F] [Fintype I] [DecidableEq I]
    {n d L : ℕ} {W C₀ D M gridBound : ℝ}
    (τ : F →+* ℂ) (x : ℝ)
    (u : Fin n × Bool → ℕ → ℤ) (w : Fin n × Bool → ℕ → F)
    (c : Fin n × Bool → Matrix I I F)
    (letters : Ξ → Matrix I I (MvPolynomial V F))
    (digitsOf : Fin n × Bool → ℤ → List Ξ)
    (out : Matrix J I F) (input : Matrix I J F)
    (hw : ∀ t k, ‖τ (w t k)‖ ≤ W) (hc : ∀ t i j, ‖τ (c t i j)‖ ≤ C₀)
    (ho : ∀ i j, ‖τ (out i j)‖ ≤ D) (hi : ∀ i j, ‖τ (input i j)‖ ≤ D)
    (hlen : ∀ t k, k ∈ waveIndices x → (digitsOf t (u t k)).length ≤ L)
    (he : ∀ t k, k ∈ waveIndices x → ∀ q ∈ digitsOf t (u t k), ∀ i j,
      let p := letters q i j
      p.totalDegree ≤ d ∧ ∑ e ∈ p.support, ‖τ (p.coeff e)‖ ≤ M)
    (hW : 0 ≤ W) (hC : 0 ≤ C₀) (hD : 0 ≤ D) (hM : 0 ≤ M)
    (y : V → ℤ) (hy : ∀ v, |(y v : ℝ)| ≤ gridBound) :
    let op := fun t z => ((digitsOf t z).map letters).prod
    let poly := fun t => (∑ k ∈ waveIndices x, (C (w t k) : MvPolynomial V F) • op t (u t k)) +
      (c t).map C
    let term := sliceMatrix poly word (out.map C) (input.map C)
    let B := (Fintype.card I : ℝ)^(n+1) * D^2 *
      (((waveIndices x).card : ℝ) * (W * ((1 + (Fintype.card I : ℝ)*M)^L *
        (max 1 gridBound)^(L*d))) + C₀)^n
    (∀ i j, ‖τ ((term.map (eval (fun v => (y v : F)))) i j)‖ ≤ B) ∧
    ∀ (a : F) i j, ‖τ ((a • term.map (eval (fun v => (y v : F)))) i j)‖ ≤ ‖τ a‖ * B := by
  intro op
  exact commonArch (d := L*d) (M := (1 + (Fintype.card I : ℝ)*M)^L)
    τ x u w c op out input hw hc ho hi
    (fun t k hk => letterMassWord τ letters _ hM (hlen t k hk) (he t k hk))
    hW hC hD (by positivity) y hy

#print axioms commonArchLetters
end Q484.ExtensionsFull
