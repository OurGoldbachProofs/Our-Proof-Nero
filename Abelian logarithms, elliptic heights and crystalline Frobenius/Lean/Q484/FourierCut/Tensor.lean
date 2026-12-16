import Q484.FourierCut.Polynomial
import Q484.FourierCut.MassBits
import Q484.Projection.TensorLetter

open scoped TensorProduct
namespace Q484.FourierCut
open MvPolynomial Q484.PositiveSection Q484.Arch Q484.Projection
set_option maxHeartbeats 1800000

def conjugateControl {F σ : Type*} [Field F] [Fintype σ] (f : MvPolynomial σ F)
    (D M : ℕ) (P H Q R : ℝ) : Prop :=
  ∀ (τ : F →+* ℂ) (d p h t r w L q J : ℕ) (K η ρ δ W : ℝ)
    (Ω : Set (Fin d → ℝ)) (z : (Fin d → ℂ) → σ → ℂ) (v : Fin d → Fin d → ℂ),
    0 ≤ P → 0 ≤ H → 0 ≤ Q → 1 ≤ W →
    P ≤ 2^p → H ≤ 2^h → Q ≤ 2^t → R ≤ (r : ℝ) → W ≤ 2^w →
    generatorBalls z Ω η ρ W → 0 < η → 0 < ρ → 0 < δ →
    (∀ x ∈ Ω, ∀ i, δ ≤ x i ∧ x i ≤ 1 - δ) →
    0 < L → 1 ≤ K → 8 * ((q : ℝ) / ρ + 2 * q / η) ≤ L →
    (2 : ℝ)^massBits (Fintype.card σ) D M p h t r w *
      (K * (2 * L)) ^ J * (4 * (L : ℝ) + 1) ^ d ≤ 2 ^ q →
    J + d < q → 2 * Real.pi ≤ K →
    (∀ i, (∑ j, ‖v i j‖) * (2 * Real.pi) ≤ K) →
    retainedJets Ω η L (massBits (Fintype.card σ) D M p h t r w) q J v
      (conjugatePolynomial τ f z)

theorem polynomial_control {F σ : Type*} [Field F] [Fintype σ] (f : MvPolynomial σ F)
    {D M bits : ℕ} {P H Q R : ℝ} (hd : f.totalDegree ≤ D)
    (hf : ∀ τ : F →+* ℂ, (∑ j ∈ f.support, ‖τ (f.coeff j)‖) ≤
      ((D:ℝ)+1)^Fintype.card σ * (P * (H * Q^M) * Real.exp R + 2/2^bits)) :
    conjugateControl f D M P H Q R := by
  intro τ d p h t r w L q J K η ρ δ W Ω z v hP hH hQ hW bp bh bt br bw hz
    hη hρ hδ hu hl ha hcut cost hdim hK hdir
  exact polynomial_truncation τ f z hd hW hz
    (coeff_mass_bits f D M bits hP hH hQ hW bp bh bt br bw hf τ)
    hη hρ hδ hu hl ha hcut cost le_rfl hdim v hK hdir

theorem tensor_letter_control {σ X Y : Type*} {F : Type} [Fintype σ] [Field F] [Fintype X] [Fintype Y]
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
      conjugateControl q D M P H Q R ∧
      ∃ L E : Matrix Y Y ℂ, (shiftedJet S e p (fun x => a x q)).map ρ =
        shiftedJet S e p b + L + E ∧ L.rank ≤ bad.card * S.card ∧
        (∀ y x, ‖E y x‖ ≤ ε / r ^ J) ∧
        ∀ y x, ‖shiftedJet S e p b y x + E y x‖ ≤ A + ε / r ^ J := by

  obtain ⟨q, hdeg, hden, hmass, he⟩ := tensor_letter (K := K) ρ i hi coordinates t w δ
    includeVar D₀ d₀ P Q hbound Z M bits D J s H hH hs hd hW hZ S hj hη hr hr' hε z f h u
    e p bad good a b hp ha hb
  exact ⟨q, hdeg, hden, hmass, polynomial_control q hdeg hmass, he⟩

end Q484.FourierCut
