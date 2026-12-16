import Q484.Readout.OrbitLetter

namespace Q484.Readout
open Q484.Arch MvPolynomial

theorem rowOrbit {σ F X Y : Type} [Field F] [Fintype Y] [DecidableEq X] {d : ℕ}
    (S : Finset (Fin d → ℕ)) (e : Y ≃ X × ↥S) (Φ p : Equiv.Perm X)
    (ρ ψ : F →+* ℂ) (r : X → (F →+* ℂ) → ℝ) (hr : ∀ x η, 0 < r x η)
    (he : ∀ x, r x ψ = r (Φ x) ρ)
    (chart : X → (F →+* ℂ) → (Fin d → ℂ) → σ → ℂ)
    (G : X → (σ →₀ ℕ) → (Fin d → ℕ) → F)
    (hG : ∀ x (q : MvPolynomial σ F) (η : F →+* ℂ) (v : Fin d → ℂ), (∀ l, ‖v l‖ = 1) →
        HasSum (fun k => η (∑ j ∈ q.support, q.coeff j * G x j k) *
          (r x η : ℂ) ^ (∑ l, k l) * ∏ l, v l ^ k l)
          (eval (chart x η v) (MvPolynomial.map η q)))
    (q : MvPolynomial σ F) (hq : MvPolynomial.map ψ q = MvPolynomial.map ρ q)
    (hc : ∀ x v, (∀ i, ‖v i‖ = 1) → chart x ψ v = chart (Φ x) ρ v)
    (U : Matrix Y Y F) (hU : U = shiftedJet S e p
        (fun x k => ∑ j ∈ q.support, q.coeff j * G x j k))
    (b : X → (Fin d → ℕ) → ℂ) {m : ℕ} {δ : ℝ} (L E : Matrix Y Y ℂ)
    (h : U.map ρ = shiftedJet S e p b + L + E)
    (hl : L.rank ≤ m) (hε : ∀ i j, ‖E i j‖ ≤ δ) :
    ∃ L' E' : Matrix Y Y ℂ, U.map ψ =
      shiftedJet S e p (fun x => b (Φ x)) + L' + E' ∧
      L'.rank ≤ m ∧ ∀ i j, ‖E' i j‖ ≤ δ := by
  subst U
  refine orbitLetter S e Φ p _ b ρ ψ ?_ L E h hl hε
  intro x
  refine series_unique (hr (Φ x) ρ)
    (fun k => ψ (∑ j ∈ q.support, q.coeff j * G x j k))
    (fun k => ρ (∑ j ∈ q.support, q.coeff j * G (Φ x) j k))
    (fun v => eval (chart (Φ x) ρ v) (MvPolynomial.map ρ q)) ?_ (hG (Φ x) q ρ)
  intro v hv
  simpa only [he x, hc x v hv, hq] using hG x q ψ v hv

end Q484.Readout
