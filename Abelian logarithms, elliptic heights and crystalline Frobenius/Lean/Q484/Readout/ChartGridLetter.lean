import Q484.Readout.IntegralGrid
import Q484.Readout.OrbitSeriesLetter
namespace Q484.Readout
open Q484.Arch Q484.Smooth MvPolynomial
open scoped NumberField

set_option maxHeartbeats 1600000 in
theorem chartGridLetter {σ F X Y : Type} [Fintype σ] [Field F] [NumberField F] [Fintype X] [Fintype Y]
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
    (I₀ I₁ : Ideal (𝓞 F))
    (chart : X → (F →+* ℂ) → (Fin d → ℂ) → σ → ℂ)
    (hz : ∀ x u, IntegralSeries (fun t : ChartTests F d => t.1)
      (fun t l => (r : ℂ) * t.2.val l) I₀ I₁ J 1 (fun t => chart x t.1 t.2.val u))
    (marked : ∀ x ∉ bad, ∀ v, (∀ j, ‖v j‖ = 1) → chart x ρ v = z x v)
    (bound : ∀ x ψ v, (∀ j, ‖v j‖ = 1) → ∀ i, ‖chart x ψ v i‖ ≤ W) :
    ∃ U : Matrix Y Y F,
      (∀ y x, IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 F)} * (I₀^D * I₁^J * factorialIdeal J)) (U y x)) ∧
      (∀ (ψ : F →+* ℂ) y x, ‖ψ (U y x)‖ ≤
        (((D : ℝ) + 1) ^ Fintype.card σ * (B * Real.exp R + 2 / (2 : ℝ) ^ bits)) * (W^D / r^J)) ∧
      ∀ (ψ : F →+* ℂ) (Φ : Equiv.Perm X), ψ i = ρ i →
        (∀ x v, (∀ i, ‖v i‖ = 1) → chart x ψ v = chart (Φ x) ρ v) →
        ∃ L E : Matrix Y Y ℂ, U.map ψ = shiftedJet S e p (fun x => b (Φ x)) + L + E ∧
          L.rank ≤ bad.card * S.card ∧ ∀ y x, ‖E y x‖ ≤ ε / r ^ J := by
  obtain ⟨_,_,_,_,_,U,_,hdU,hbU,horb⟩ :=
    orbitSeriesLetter ρ i hi P Z M bits D J hd hB hW hP hZ S hj hη hr hr' hε
      z f h u e p bad good b hp hb (fun _ => ChartTests F d) (fun _ t => t.1)
      (fun _ t => t.2.val) (fun x t => chart x t.1 t.2.val) (fun _ _ => (r : ℂ))
      I₀ I₁ hz (fun x hx v hv => ⟨(ρ,⟨v,hv⟩),rfl,rfl,marked x hx v hv,rfl⟩)
      chart (fun _ ψ v hv => ⟨(ψ,⟨v,hv⟩),rfl,rfl,rfl,rfl⟩) bound
  exact ⟨U,hdU,hbU,horb⟩

end Q484.Readout
