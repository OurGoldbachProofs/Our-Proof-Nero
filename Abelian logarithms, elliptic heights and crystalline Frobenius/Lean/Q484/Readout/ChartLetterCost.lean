import Q484.Readout.ChartCost

namespace Q484.Readout
open Q484.Smooth Q484.Arch MvPolynomial
open scoped NumberField

set_option maxHeartbeats 1200000 in
theorem chartLetterCost {σ F X Y : Type*} [Fintype σ] [Field F] [NumberField F] [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] {d : ℕ}
    (ρ : F →+* ℂ) (i : F) (hi : ρ i = Complex.I)
    (P Z : MvPolynomial σ ℂ) (M bits D J : ℕ)
    (hd : P.totalDegree + M * Z.totalDegree ≤ D)
    {B R W η K r ε : ℝ} (hB : 0 ≤ B) (hW : 1 ≤ W)
    (hP : ∀ z : σ → ℂ, (∀ j, ‖z j‖ = 1) → ‖eval z P‖ ≤ B)
    (hZ : ∀ z : σ → ℂ, (∀ j, ‖z j‖ = 1) → ‖eval z Z‖ ≤ R)
    (S : Finset (Fin d → ℕ)) (hj : ∀ k ∈ S, (∑ l, k l) ≤ J)
    (hη : 0 < η) (hr : 0 < r) (hr' : r ≤ 1) (hε : 0 ≤ ε)
    (z : X → (Fin d → ℂ) → σ → ℂ) (f h u : X → (Fin d → ℂ) → ℂ)
    (e : Y ≃ X × ↥S) (p : Equiv.Perm X) (bad : Finset X)
    (good : ∀ x ∉ bad, ∀ v, (∀ j, ‖v j‖ = 1) →
      (∀ j, ‖z x v j‖ ≤ W) ∧ 4 * η ≤ ‖h x v‖ ∧ ‖u x v‖ ≤ K * (2 * η) ^ M ∧
      8 * ‖eval (z x v) Z‖ ≤ (M : ℝ) ∧
      eval (z x v) P = (f x v * h x v ^ M - u x v) / h x v ^ M ∧
      2 / (2 : ℝ) ^ bits * (((D : ℝ) + 1) ^ Fintype.card σ * W ^ D) +
          (K * Real.exp ‖eval (z x v) Z‖ + 2 * ‖f x v‖) * (1 / 2 : ℝ) ^ M ≤ ε)
    (a : X → MvPolynomial σ F → (Fin d → ℕ) → F) (b : X → (Fin d → ℕ) → ℂ)
    {A : ℝ} (hp : ∀ y x, ‖shiftedJet S e p b y x‖ ≤ A)
    (ha : ∀ x ∉ bad, ∀ q v, (∀ j, ‖v j‖ = 1) →
      HasSum (fun k => ρ (a x q k) * (r : ℂ) ^ (∑ l, k l) * ∏ l, v l ^ k l)
        (eval (z x v) (MvPolynomial.map ρ q)))
    (hb : ∀ x ∉ bad, ∀ v, (∀ j, ‖v j‖ = 1) →
      HasSum (fun k => b x k * (r : ℂ) ^ (∑ l, k l) * ∏ l, v l ^ k l)
        (f x v * Complex.exp (eval (z x v) Z)))
    (G : (σ →₀ ℕ) → Matrix Y Y F) (I : Ideal (𝓞 F)) {H : ℝ} (hH : 0 ≤ H)
    (hex : ∀ q : MvPolynomial σ F, q.totalDegree ≤ D → ∀ y x,
      shiftedJet S e p (fun t => a t q) y x = ∑ j ∈ q.support, q.coeff j * G j y x)
    (hden : ∀ q : MvPolynomial σ F, q.totalDegree ≤ D → ∀ j ∈ q.support,
      ∀ y x, IdealClears I (G j y x))
    (hg : ∀ q : MvPolynomial σ F, q.totalDegree ≤ D → ∀ (τ : F →+* ℂ) j,
      j ∈ q.support → ∀ y x, ‖τ (G j y x)‖ ≤ H) :
    ∃ q : MvPolynomial σ F, q.totalDegree ≤ D ∧
      (∀ j, ∃ l n : ℤ, (2 : F) ^ bits * q.coeff j = (l : F) + (n : F) * i) ∧
      ∃ U : Matrix Y Y F, U = shiftedJet S e p (fun t => a t q) ∧
      (∀ y x, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)} * I) (U y x)) ∧
      (∀ (τ : F →+* ℂ) y x, ‖τ (U y x)‖ ≤
        (((D : ℝ) + 1) ^ Fintype.card σ * (B * Real.exp R + 2 / (2 : ℝ) ^ bits)) * H) ∧
      ∃ L E : Matrix Y Y ℂ, U.map ρ = shiftedJet S e p b + L + E ∧
        L.rank ≤ bad.card * S.card ∧ (∀ y x, ‖E y x‖ ≤ ε / r ^ J) ∧
        ∀ y x, ‖shiftedJet S e p b y x + E y x‖ ≤ A + ε / r ^ J := by
  obtain ⟨q,hq,den,mass,approx⟩ := chart_letter ρ i hi P Z M bits D J hd hB hW hP hZ
    S hj hη hr hr' hε z f h u e p bad good a b hp ha hb
  obtain ⟨clear,size⟩ := chartCost ρ i hi bits q den hH mass _ G (hex q hq) I
    (hden q hq) (hg q hq)
  exact ⟨q,hq,den,_,rfl,clear,size,approx⟩

end Q484.Readout
