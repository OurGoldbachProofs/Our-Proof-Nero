import Q484.Projection.Letter
import Q484.PositiveSection.Tensor
open scoped TensorProduct

namespace Q484.Projection
open MvPolynomial Q484.PositiveSection Q484.Arch
set_option maxHeartbeats 900000
theorem tensor_letter {σ X Y : Type*} {F : Type} [Fintype σ] [Field F] [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] {d : ℕ}
    (ρ : F →+* ℂ) (i : F) (hi : ρ i = Complex.I)
    {I μ ν B : Type} [Fintype I] [CommRing B] [Algebra F B] [Algebra F ℂ]
    (coordinates : I → B) (t : μ → B) (w : ν → B) (δ : B)
    (includeVar : (μ ⊕ ν ⊕ Unit) → σ)
    (D₀ d₀ : ℕ) (P Q : ℝ) (hbound : BoundAt F coordinates t w δ D₀ d₀ P Q)
    (Z : MvPolynomial σ ℂ) (M bits D J : ℕ)
    (s : B ⊗[F] ℂ) (H : ℝ) (hH : 0 ≤ H)
    (hs : ∀ φ : B →ₐ[F] ℂ, ‖chartEval φ s * frame coordinates φ ^ M‖ ≤ H)
    (hd : D₀ + d₀ * (M+1) + 1 + 1 + M * Z.totalDegree ≤ D)
    {R W η K r ε : ℝ} (hW : 1 ≤ W)

    (hZ : ∀ z : σ → ℂ, (∀ j, ‖z j‖ = 1) → ‖eval z Z‖ ≤ R)
    (S : Finset (Fin d → ℕ)) (hj : ∀ k ∈ S, (∑ l, k l) ≤ J)
    (hη : 0 < η) (hr : 0 < r) (hr' : r ≤ 1) (hε : 0 ≤ ε)
    (z : X → (Fin d → ℂ) → σ → ℂ) (f h u : X → (Fin d → ℂ) → ℂ)
    (e : Y ≃ X × ↥S) (p : Equiv.Perm X) (bad : Finset X)
    (good : ∀ x ∉ bad, ∀ v, (∀ j, ‖v j‖ = 1) →
      (∀ j, ‖z x v j‖ ≤ W) ∧ 4 * η ≤ ‖h x v‖ ∧ ‖u x v‖ ≤ K * (2 * η) ^ M ∧
      8 * ‖eval (z x v) Z‖ ≤ (M : ℝ) ∧
      (∃ φ : B →ₐ[F] ℂ, φ δ ≠ 0 ∧ z x v ∘ includeVar =
        Sum.elim (fun j => φ (t j)) (Sum.elim (fun j => φ (w j)) (fun _ => (φ δ)⁻¹)) ∧
        chartEval φ s * h x v ^ M = f x v * h x v ^ M - u x v) ∧
      2 / (2 : ℝ) ^ bits * (((D : ℝ) + 1) ^ Fintype.card σ * W ^ D) +
          (K * Real.exp ‖eval (z x v) Z‖ + 2 * ‖f x v‖) * (1 / 2 : ℝ) ^ M ≤ ε)
    (a : X → MvPolynomial σ F → (Fin d → ℕ) → F) (b : X → (Fin d → ℕ) → ℂ)
    {A : ℝ} (hp : ∀ y x, ‖shiftedJet S e p b y x‖ ≤ A)
    (ha : ∀ x ∉ bad, ∀ q v, (∀ j, ‖v j‖ = 1) →
      HasSum (fun k => ρ (a x q k) * (r : ℂ) ^ (∑ l, k l) * ∏ l, v l ^ k l)
        (eval (z x v) (MvPolynomial.map ρ q)))
    (hb : ∀ x ∉ bad, ∀ v, (∀ j, ‖v j‖ = 1) →
      HasSum (fun k => b x k * (r : ℂ) ^ (∑ l, k l) * ∏ l, v l ^ k l)
        (f x v * Complex.exp (eval (z x v) Z))) :
    ∃ q : MvPolynomial σ F, q.totalDegree ≤ D ∧
      (∀ j, ∃ l n : ℤ, (2 : F) ^ bits * q.coeff j = (l : F) + (n : F) * i) ∧
      (∀ τ : F →+* ℂ, (∑ j ∈ q.support, ‖τ (q.coeff j)‖) ≤
        ((D : ℝ) + 1) ^ Fintype.card σ * (P * (H * Q^M) * Real.exp R + 2 / (2 : ℝ) ^ bits)) ∧
      ∃ L E : Matrix Y Y ℂ, (shiftedJet S e p (fun x => a x q)).map ρ =
        shiftedJet S e p b + L + E ∧ L.rank ≤ bad.card * S.card ∧
        (∀ y x, ‖E y x‖ ≤ ε / r ^ J) ∧
        ∀ y x, ‖shiftedJet S e p b y x + E y x‖ ≤ A + ε / r ^ J := by
  obtain ⟨κ, hκ, g, c, he⟩ := tensor_expansion s
  refine section_letter (K := K) ρ i hi coordinates t w δ includeVar D₀ d₀ P Q hbound
    Z M bits D J g c H hH ?_ hd hW hZ S hj hη hr hr' hε z f h u e p bad ?_ a b hp ha hb
  · intro φ
    rw [← he]
    exact hs φ
  · intro x hx v hv
    obtain ⟨hw, hh, hu, hz, ⟨φ, hφ, hvar, hval⟩, hbudget⟩ := good x hx v hv
    refine ⟨hw, hh, hu, hz, ⟨φ, hφ, hvar, ?_⟩, hbudget⟩
    have hn : h x v ≠ 0 := norm_pos_iff.mp ((show 0 < 4 * η by positivity).trans_le hh)
    rw [← he, eq_div_iff (pow_ne_zero M hn)]
    exact hval

end Q484.Projection
