import Q484.Readout.NodeDerivativeSeries
import Q484.Readout.GridJetValues
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Topology Classical
namespace Q484.Readout
open Q484.Geometry Q484.Arch Q484.TangentBase MvPolynomial
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {I F : Type} [Field F] {n : ℕ}

variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
    {E : VectorExtension A} {ρ : Type} [Fintype ρ]
    {base : fieldSource K ⟶ E.total}

def nodeTranslate (B : RegularChart E.total base ρ)
    (exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ)
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    (x : fieldRows E.total ℂ) (b : ℂ) (y : Fin n → ρ → ℂ) (w : Fin n → ℂ) :
    Unit ⊕ (Option (Fin n) × ρ) → ℂ
  | .inl _ => b
  | .inr (none,j) => sectionAt B (B.coord j) (x + exp (t.symm w))
  | .inr (some i,j) => y i j

set_option maxHeartbeats 2400000 in
theorem nodeTranslate_hasSum (B : RegularChart E.total base ρ)
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ}
    (h : complexExponential E exp)
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    (x : fieldRows E.total ℂ) (hx : x.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ B.U)
    (b : ℂ) (y : Fin n → ρ → ℂ)
    (Δ : Fin n → Γ(E.total.left, B.U) → Γ(E.total.left, B.U))
    (hΔ : ∀ u : fieldRows E.total ℂ, ∀ hu : u.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ B.U,
      ∀ s i, Lie.eval _ _ (t.symm (Pi.single i 1)) ((translatedSectionChart B u hu s).germ ()) =
        sectionValue B.U (Δ i s) u.toMul.left hu)
    (σ : F →+* ℂ)
    (D : Fin n → Derivation F (MvPolynomial (Unit ⊕ (Option (Fin n) × ρ)) F)
      (MvPolynomial (Unit ⊕ (Option (Fin n) × ρ)) F))
    (hc : ∀ i, D i (X (.inl ())) = 0)
    (hf : ∀ i l j, D i (X (.inr (some l,j))) = 0)
    (hm : ∀ᶠ w in 𝓝 (0 : Fin n → ℂ), ∀ i j,
      eval (nodeTranslate B exp t x b y w) (MvPolynomial.map σ (D i (X (.inr (none,j))))) =
        sectionAt B (Δ i (B.coord j)) (x + exp (t.symm w)))
    (q : MvPolynomial (Unit ⊕ (Option (Fin n) × ρ)) F) :
    ∀ᶠ w in 𝓝 (0 : Fin n → ℂ),
      HasSum (fun k => eval (nodeTranslate B exp t x b y 0)
        (MvPolynomial.map σ (nodeDerivativePolynomial D q k)) * ∏ i, w i ^ k i)
        (eval (nodeTranslate B exp t x b y w) (MvPolynomial.map σ q)) := by
  apply nodeDerivativeFamily
  · rintro (⟨⟩ | ⟨(_ | l),j⟩)
    · exact analyticAt_const
    · exact sectionAt_analytic B h t x hx (B.coord j)
    · exact analyticAt_const
  · intro v
    rintro (⟨⟩ | ⟨(_ | l),j⟩)
    · filter_upwards with a
      simp only [hc, map_zero, mul_zero, Finset.sum_const_zero]
      exact hasDerivAt_const a b
    · have ht : Tendsto (fun a : ℂ => a • v) (𝓝 0) (𝓝 0) := by
        simpa using! (continuous_id.smul continuous_const :
          Continuous (fun a : ℂ => a • v)).continuousAt (x := 0) |>.tendsto
      filter_upwards [ht.eventually hm, sectionAt_directional B h t x hx Δ hΔ v (B.coord j)]
        with a ha hd
      simp only [ha]
      exact hd
    · filter_upwards with a
      simp only [hf, map_zero, mul_zero, Finset.sum_const_zero]
      exact hasDerivAt_const a (y l j)


end
end Q484.Readout

