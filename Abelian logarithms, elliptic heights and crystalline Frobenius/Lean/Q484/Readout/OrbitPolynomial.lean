import Q484.Readout.OrbitLetter

namespace Q484.Readout
open Q484.Arch MvPolynomial

theorem orbitPolynomial {σ F X Y : Type} [Field F] [Fintype Y] [DecidableEq X] {d : ℕ}
    (S : Finset (Fin d → ℕ)) (e : Y ≃ X × ↥S) (Φ p : Equiv.Perm X)
    (ρ ψ : F →+* ℂ) {r : ℝ} (hr : 0 < r)
    (T : X → Type) (τ : ∀ x, T x → F →+* ℂ) (w : ∀ x, T x → Fin d → ℂ)
    (ζ : ∀ x, T x → σ → ℂ) (rad : ∀ x, T x → ℂ)
    (chart : X → (F →+* ℂ) → (Fin d → ℂ) → σ → ℂ)
    (all : ∀ x η v, (∀ j, ‖v j‖ = 1) → ∃ t : T x,
      τ x t = η ∧ w x t = v ∧ ζ x t = chart x η v ∧ rad x t = (r : ℂ))
    (G : X → (σ →₀ ℕ) → (Fin d → ℕ) → F)
    (hG : ∀ x (q : MvPolynomial σ F) (t : T x),
        HasSum (fun k => τ x t (∑ j ∈ q.support, q.coeff j * G x j k) *
          rad x t ^ (∑ l, k l) * ∏ l, w x t l ^ k l)
          (eval (ζ x t) (MvPolynomial.map (τ x t) q)))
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
  refine orbitJet_coeff Φ _ ρ ψ hr
    (fun x v => eval (chart x ρ v) (MvPolynomial.map ρ q)) ?_ ?_
  · intro x v hv
    obtain ⟨t, ht, hw, hz, ht'⟩ := all x ρ v hv
    simpa only [ht, hw, hz, ht'] using hG x q t
  · intro x v hv
    obtain ⟨t, ht, hw, hz, ht'⟩ := all x ψ v hv
    simpa only [ht, hw, hz, ht', hq, hc x v hv] using hG x q t

end Q484.Readout

