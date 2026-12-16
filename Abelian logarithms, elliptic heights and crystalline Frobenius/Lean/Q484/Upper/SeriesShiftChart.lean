import Q484.Readout.OrbitSeriesLetter

import Q484.Upper.ShiftChart
namespace Q484.Upper
open Q484.Readout
open Q484.Arch Q484.Smooth MvPolynomial
open scoped NumberField

set_option maxHeartbeats 4000000 in
theorem orbitSeriesShiftChart {σ F X Y : Type} [Fintype σ] [Field F] [NumberField F] [Fintype X] [Fintype Y]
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
    (b : X → (Fin d → ℕ) → ℂ)
    {A : ℝ} (hp : ∀ y x, ‖shiftedJet S e p b y x‖ ≤ A)
    (hb : ∀ x ∉ bad, ∀ v, (∀ j, ‖v j‖ = 1) →
      HasSum (fun k => b x k * (r : ℂ) ^ (∑ l, k l) * ∏ l, v l ^ k l)
        (f x v * Complex.exp (eval (z x v) Z)))
    (T : X → Type) (τ : ∀ x, T x → F →+* ℂ) (w : ∀ x, T x → Fin d → ℂ)
    (ζ : ∀ x, T x → σ → ℂ) (rad : ∀ x, T x → ℂ)
    (I₀ I₁ : Ideal (𝓞 F))
    (hz : ∀ x j, IntegralSeries (τ x) (fun t l => rad x t * w x t l) I₀ I₁ J 1 (fun t => ζ x t j))
    (marked : ∀ x ∉ bad, ∀ v, (∀ j, ‖v j‖ = 1) → ∃ t : T x,
      τ x t = ρ ∧ w x t = v ∧ ζ x t = z x v ∧ rad x t = (r : ℂ))
    (chart : X → (F →+* ℂ) → (Fin d → ℂ) → σ → ℂ)
    (all : ∀ x ψ v, (∀ j, ‖v j‖ = 1) → ∃ t : T x,
      τ x t = ψ ∧ w x t = v ∧ ζ x t = chart x ψ v ∧ rad x t = (r : ℂ))
    (bound : ∀ x ψ v, (∀ j, ‖v j‖ = 1) → ∀ i, ‖chart x ψ v i‖ ≤ W) :
    ∃ G : X → (σ →₀ ℕ) → (Fin d → ℕ) → F,
      (∀ x (q : MvPolynomial σ F) (t : T x),
        HasSum (fun k => τ x t (∑ j ∈ q.support, q.coeff j * G x j k) *
          rad x t ^ (∑ l, k l) * ∏ l, w x t l ^ k l)
          (eval (ζ x t) (MvPolynomial.map (τ x t) q))) ∧
      ∃ q : MvPolynomial σ F, q.totalDegree ≤ D ∧
      (∀ j, ∃ l n : ℤ, (2 : F) ^ bits * q.coeff j = (l : F) + (n : F) * i) ∧
      ∃ U : Matrix Y Y F, U = shiftedJet S e p
        (fun x k => ∑ j ∈ q.support, q.coeff j * G x j k) ∧
      (∀ y x, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)} * (I₀^D * I₁^J * factorialIdeal J)) (U y x)) ∧
      (∀ (ψ : F →+* ℂ) y x, ‖ψ (U y x)‖ ≤
        (((D : ℝ) + 1) ^ Fintype.card σ * (B * Real.exp R + 2 / (2 : ℝ) ^ bits)) * (W^D / r^J)) ∧
      ∀ (ψ : F →+* ℂ) (Φ : Equiv.Perm X), ψ i = ρ i →
        (∀ x v, (∀ i, ‖v i‖ = 1) → chart x ψ v = chart (Φ x) ρ v) →
        ∀ {Spect : Type} [Fintype Spect] [DecidableEq Spect]
          {k N : ℕ} [NeZero N] (shift : Fin k → ℤ)
          (_hS : ∀ a ∈ S, ∀ j, j ≤ a → j ∈ S)
          (φ : X → (Fin k → ℤ) →+ ℂ) (ξ : X → (Fin k → ℤ) →+ (Fin d → ℂ))
          (c φ₀ : X → Spect → ℂ) (ξ₀ : X → Spect → Fin d → ℂ)
          (θ : X → ℂ) (δ : X → Fin d → ℂ),
          (∀ t, φ (p t) = φ t) → (∀ t, ξ (p t) = ξ t) →
          (∀ t y, c (p t) y = c t y) →
          (∀ t y, φ₀ (p t) y - φ₀ t y = θ t) →
          (∀ t y, ξ₀ (p t) y - ξ₀ t y = δ t) →
          ∀ (C : Matrix Y (Spect × (Fin k → Fin N)) ℂ) (cost : ℕ) (tol : ℝ),
          C = stationColumn e
            (fun t (y : Spect × (Fin k → Fin N)) =>
              c t y.1 * Complex.exp (φ₀ t y.1 + φ t (registerLift y)))
            (fun t y => ξ₀ t y.1 + ξ t (registerLift y)) →
          bad.card * S.card + Fintype.card Spect * (crossingRows N (-shift)).card ≤ cost →
          ε / r ^ J ≤ tol →
          (∀ t j, b (Φ t) j = stationJetCoeff
            (fun t => Complex.exp (θ t + φ t (-shift))) (fun t => δ t + ξ t (-shift)) t j) →
          Nonempty (ShiftChart ψ U C shift cost tol) := by
  obtain ⟨G,hG,q,hq,hdq,U,hU,hden,hbound,horb⟩ :=
    orbitSeriesLetter ρ i hi P Z M bits D J hd hB hW hP hZ S hj hη hr hr' hε
      z f h u e p bad good b hp hb T τ w ζ rad I₀ I₁ hz marked chart all bound
  refine ⟨G,hG,q,hq,hdq,U,hU,hden,hbound,?_⟩
  intro ψ Φ hψ hc Spect instS decS k N instN shift hS φ ξ c φ₀ ξ₀ θ δ hφ hξ hc' hθ hδ C cost tol hcol hcost htol he
  obtain ⟨L,E,heq,hl,herr⟩ := horb ψ Φ hψ hc
  refine ⟨{ T := X, d := d, S := S, hS := hS, e := e, p := p,
            φ := φ, z := ξ, c := c, φ₀ := φ₀, z₀ := ξ₀, θ := θ, w := δ,
            hφ := hφ, hz := hξ, hc := hc', hθ := hθ, hw := hδ,
            column := hcol, bad := bad, cost := hcost, selective := ?_ }⟩
  intro coeff
  rw [show (fun x => b (Φ x)) = coeff from funext fun t => funext (he t)] at heq
  exact ⟨L,E,heq,hl,fun j l => (herr j l).trans htol⟩

end Q484.Upper
