import Q484.ReceivingFull.TrueBlock
import Q484.Smooth.GlobalShiftLetter
import Q484.Readout.ShiftBasis

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain
open scoped CategoryTheory.MonObj Classical
namespace Q484.ChartPhysical
open Q484.Criterion Q484.Local Q484.Smooth Q484.Main Q484.Division Q484.Readout
open Q484.Geometry Q484.Arch Q484.Spread Q484.TangentBase Q484.PositiveSection
open Q484.ReceivingFull

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
set_option maxRecDepth 4096

/-- Restrict the uniform jet presentation to the same true letters for all
receiving places and all complex embeddings. -/
theorem trueRows {K F A B : Type} [Field K] [NumberField K] [Algebra K ℂ]
    [Field F] [NumberField F] [Algebra K F] {k m : ℕ}
    {V : AbelianVariety K} {E : VectorExtension V} {n N l : ℕ} [NeZero N]
    {J : Type} [Fintype J] {base : fieldSource K ⟶ E.total}
    (C : RegularChart E.total base J) (params : E.parameters (Fin n)) (good : chartGood params)
    (Q : fieldRows E.total F) (label : (Fin n → ZMod N) →+ fieldRows E.total F)
    (h : Fin l ≃ Unit ⊕ (Option (Fin n) × Fin n))
    (order M bitsMax D₀ d : ℕ) (Q₀ : ℝ) (im : K)
    (r : (A × ((Fin k → ℤ) ⊕ Finset (Fin k))) × B → ℝ)
    (raw : (A × ((Fin k → ℤ) ⊕ Finset (Fin k))) × B →
      Matrix (JetIndex l order × FullGrid (Fin n) N) (JetIndex l order × FullGrid (Fin n) N) F)
    (τ : F →ₐ[K] ℂ)
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ}
    (hexp : complexExponential E exp)
    (Δ : Fin n → Γ(E.total.left,C.U) → Γ(E.total.left,C.U))
    (hΔ : SectionDirectionsL (E := E) C params good Δ)
    (hp : ∀ w, polynomialRowBits C params good Q label (h.symm (.inl ())) (shiftBlock h)
      (globalJetOrder (FullGrid (Fin n) N) l order) M bitsMax D₀ d Q₀ im (r w) (raw w)) :
    ∃ bits : BoundedAlphabet (A × B) k m → ℕ,
    ∃ q : BoundedAlphabet (A × B) k m → MvPolynomial (Unit ⊕ (Option (Fin n) × J)) F,
      (∀ u, bits u ≤ bitsMax) ∧
      (∀ u, raw (trueIndex u) = shiftedJet (jetIndices l order)
        (globalJetOrder (FullGrid (Fin n) N) l order) 1
        (letterCoeff (q u) ∘ letterCoordinates C Q label (h.symm (.inl ())) (shiftBlock h) Δ)) ∧
      (∀ u, (q u).totalDegree ≤ ((n+1)*(D₀+d+2)+2)*(M+1)) ∧
      (∀ (ψ : F →+* ℂ) u a, ‖ψ ((q u).coeff a)‖ ≤
        Real.exp (((↑(n+1 : ℕ) : ℝ)*(3+Real.log Q₀)+2)*M) * Real.exp (r (trueIndex u)) +
          2 / (2:ℝ)^(bits u)) ∧
      ∀ u a, ∃ b c : ℤ, (2:F)^(bits u) * (q u).coeff a =
        (b:F) + (c:F) * algebraMap K F im := by
  obtain ⟨bits,q,hbits,hZ,hd,hc,hden⟩ := trueBlock_extract C params good Q label
    (h.symm (.inl ())) (shiftBlock h) (globalJetOrder (FullGrid (Fin n) N) l order)
    M bitsMax D₀ d Q₀ im r raw τ hexp Δ hΔ hp
  exact ⟨fun u => bits (trueIndex u), fun u => q (trueIndex u),
    fun u => hbits (trueIndex u), fun u => hZ (trueIndex u),
    fun u => hd (trueIndex u), fun ψ u => hc ψ (trueIndex u), fun u => hden (trueIndex u)⟩

end Q484.ChartPhysical
#print axioms Q484.ChartPhysical.trueRows
