import Q484.PositiveSection.ZeroQEnvelope
import Q484.Local.ZeroGridUniform

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.PositiveSection
open Q484.Readout Q484.Geometry Q484.Arch Q484.Spread Q484.TangentBase Q484.Local Q484.Main
set_option maxHeartbeats 4200000
set_option backward.isDefEq.respectTransparency false

theorem zeroQUniform {K L U : Type} [Field K] [NumberField K] [Algebra K ℂ]
    [Field L] [NumberField L] [Algebra K L]
    {A : AbelianVariety K} {E : VectorExtension A} {n N : ℕ} [NeZero N]
    {ρ : Type} [Fintype ρ] {x₀ : fieldSource K ⟶ E.total}
    (C : RegularChart E.total x₀ ρ) (params : E.parameters (Fin n)) (good : chartGood params)
    (Q : fieldRows E.total L) (label : (Fin n → ZMod N) →+ fieldRows E.total L)
    {l : ℕ} (i : Fin l) (e : Option (Fin n) → Fin n ↪ Fin l)
    {S : Finset (Fin l → ℕ)} {Y : Type} (idx : Y ≃ FullGrid (Fin n) N × ↥S)
    (M bitsMax D₀ d : ℕ) (Q₀ : ℝ) (im : K) (r₀ : U → ℝ) (raw : U → Matrix Y Y L)
    (ψ : L →ₐ[K] ℂ) (him : ψ (algebraMap K L im) = Complex.I)
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ}
    (hexp : complexExponential E exp)
    (Δ : Fin n → Γ(E.total.left,C.U) → Γ(E.total.left,C.U))
    (hΔ : SectionDirectionsL (E := E) C params good Δ)
    (r : ℝ) (hr : ∀ u, r₀ u ≤ r)
    (hp : ∀ u, polynomialRowBits C params good Q label i e idx M bitsMax D₀ d Q₀ im
      (r₀ u) (raw u)) :
    let D := ((n+1) * (D₀ + d + 2) + 2) * (M + 1)
    let B := Real.exp (((↑(n+1 : ℕ) : ℝ) * (3 + Real.log Q₀) + 2) * M)
    ∃ (bits : U → ℕ) (q : U → MvPolynomial (Unit ⊕ (Option (Fin n) × ρ)) L),
      (∀ u, bits u ≤ bitsMax) ∧
      (∀ u, raw u = shiftedJet S idx 1 (fun x =>
        letterCoeff (q u) (letterCoordinates C Q label i e Δ x))) ∧
      (∀ u Δ₀, SectionDirectionsL (E := E) C params good Δ₀ → ∀ x,
        letterCoeff (q u) (letterCoordinates C 0 label i e Δ₀ x) =
        letterCoeff (q u) (letterCoordinates C 0 label i e Δ x)) ∧
      (∀ u, (q u).totalDegree ≤ D) ∧
      (∀ u (τ : L →+* ℂ) m, ‖τ ((q u).coeff m)‖ ≤ B * Real.exp (r₀ u) + 2 / (2:ℝ)^(bits u)) ∧
      (∀ u m, ∃ a c : ℤ, (2:L)^(bits u) * (q u).coeff m =
        (a:L) + (c:L) * algebraMap K L im) ∧
      jointEnvelope (K := L) (fun z => ∃ u m, (q u).coeff m = z)
        (bitsMax * Real.log 2 + Real.log (max 1 (B * Real.exp r + 2))) := by
  intro D B
  have hroot : (algebraMap K L im)^2 = -1 := by
    apply ψ.injective
    change ψ ((algebraMap K L im)^2) = ψ (-1)
    rw [map_pow, him, Complex.I_sq, map_neg, map_one]
  have hex (u : U) := polynomialRowBits.uniformJet C params good Q label i e idx M bitsMax
    D₀ d Q₀ im (r₀ u) (raw u) ψ hexp Δ hΔ (hp u)
  choose bits hb q hraw hzero hd ha hden using hex
  exact ⟨bits, q, hb, hraw, hzero, hd, ha, hden,
    zeroQEnvelope q bits bitsMax _ hroot hb hden B (Real.exp_pos _).le r₀ r hr ha⟩

end Q484.PositiveSection
#print axioms Q484.PositiveSection.zeroQUniform

