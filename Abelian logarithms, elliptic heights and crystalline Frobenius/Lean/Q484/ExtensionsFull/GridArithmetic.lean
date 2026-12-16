import Q484.ExtensionsFull.CommonDen
import Q484.ExtensionsFull.CommonDenLetters
namespace Q484.ExtensionsFull
open NumberField Q484.Smooth Q484.Criterion Q484.Tensor MvPolynomial
open scoped Classical
set_option maxHeartbeats 3800000

theorem gridArithmetic {F I J V Ξ : Type} [Field F] [NumberField F]
    [Fintype I] [DecidableEq I] [Fintype V]
    {n d L : ℕ} {W C₀ D M gridBound : ℝ}
    (x : ℝ) (u : Fin n × Bool → ℕ → ℤ) (w : Fin n × Bool → ℕ → F)
    (c : Fin n × Bool → Matrix I I F)
    (letters : Ξ → Matrix I I (MvPolynomial V F))
    (digitsOf : Fin n × Bool → ℤ → List Ξ)
    (out : Matrix J I F) (input : Matrix I J F)
    (R E : Ideal (𝓞 F)) (hR : R ≠ ⊥) (hE : E ≠ ⊥)
    (dw : ∀ t k, IdealClears R (w t k)) (dc : ∀ t i j, IdealClears (R^2) (c t i j))
    (do₀ : ∀ i j, IdealClears R (out i j)) (di : ∀ i j, IdealClears R (input i j))
    (de : ∀ t k, k ∈ waveIndices x → ∀ q ∈ digitsOf t (u t k), ∀ i j e,
      IdealClears E ((letters q i j).coeff e))
    (hw : ∀ τ : F →ₐ[ℚ] ℂ, ∀ t k, ‖τ (w t k)‖ ≤ W)
    (hc : ∀ τ : F →ₐ[ℚ] ℂ, ∀ t i j, ‖τ (c t i j)‖ ≤ C₀)
    (ho : ∀ τ : F →ₐ[ℚ] ℂ, ∀ i j, ‖τ (out i j)‖ ≤ D)
    (hi : ∀ τ : F →ₐ[ℚ] ℂ, ∀ i j, ‖τ (input i j)‖ ≤ D)
    (hlen : ∀ t k, k ∈ waveIndices x → (digitsOf t (u t k)).length ≤ L)
    (he : ∀ τ : F →ₐ[ℚ] ℂ, ∀ t k, k ∈ waveIndices x → ∀ q ∈ digitsOf t (u t k), ∀ i j,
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
    let G := R * ((R^2 * E^L)^n * R)
    let cost := (2 * normalizedLogNorm R + n * (2 * normalizedLogNorm R +
      normalizedLogNorm (E^L))) / Real.log 2 + Real.logb 2 (max 1 B)
    let sample := term.map (eval (fun v => (y v : F)))
    G ≠ ⊥ ∧ normalizedLogNorm G / Real.log 2 ≤ cost ∧
      (∀ i j, IdealClears G (sample i j)) ∧
      ∀ τ : F →ₐ[ℚ] ℂ, ∀ i j, normalizedLogNorm G / Real.log 2 +
        Real.logb 2 (max 1 ‖τ (sample i j)‖) ≤ cost := by
  intro op poly term B G cost sample
  obtain ⟨hne,hden⟩ := commonDenHeight R (E^L) n hR (pow_ne_zero _ hE)
  have hG : normalizedLogNorm G = _ := hden
  refine ⟨hne,?_,?_,?_⟩
  · unfold cost
    rw [hG]
    exact le_add_of_nonneg_right (Real.logb_nonneg (by norm_num) (le_max_left _ _))
  · exact (commonDen R (E^L) x u w c op out input dw dc do₀ di
      (fun t k hk => commonDenLetters E letters _ (hlen t k hk) (de t k hk))).2.1 y
  · intro τ i j
    have hm := (commonArchLetters τ.toRingHom x u w c letters digitsOf out input
      (hw τ) (hc τ) (ho τ) (hi τ) hlen (he τ) hW hC hD hM y hy).1 i j
    unfold cost
    rw [hG]
    exact add_le_add le_rfl (Real.logb_le_logb_of_le (by norm_num)
      (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) (max_le_max le_rfl hm))

#print axioms gridArithmetic
end Q484.ExtensionsFull
