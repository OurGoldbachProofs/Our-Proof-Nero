import Q484.PositiveSection.ZeroDiscArch
import Q484.PositiveSection.ZeroWordPresentation
import Q484.PositiveSection.ZeroWordSectionArch

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj Classical
namespace Q484.PositiveSection
open Q484.Local Q484.Readout Q484.Geometry Q484.Arch Q484.Spread MvPolynomial
set_option maxHeartbeats 2400000

theorem zeroWordPresentationMax {K F U : Type} [Field K] [Field F] [Algebra K F] [NumberField F]
    {V : AbelianVariety K} {E : VectorExtension V} {ρ : Type} [Fintype ρ]
    {n N l : ℕ} [NeZero N] {base : fieldSource K ⟶ E.total}
    (h : Fin l ≃ Unit ⊕ (Option (Fin n) × Fin n))
    (C : RegularChart E.total base ρ)
    (label : (Fin n → ZMod N) →+ fieldRows E.total F)
    (i : Fin l) (e : Option (Fin n) → Fin n ↪ Fin l)
    (Δ : Fin n → Γ(E.total.left,C.U) → Γ(E.total.left,C.U))
    (q : U → MvPolynomial (Unit ⊕ (Option (Fin n) × ρ)) F)
    (A J : ℕ)
    (W : Fin l → (Unit ⊕ (Option (Fin n) × ρ)) →
      MvPolynomial (Unit ⊕ (Option (Fin n) × ρ)) F)
    (d b : ℕ) (H G : ℝ)
    (hd : ∀ u, (q u).totalDegree ≤ d)
    (he : ∀ t j, (W t j).totalDegree ≤ b)
    (hc : jointEnvelope (K := F) (fun z => ∃ u a, (q u).coeff a = z) H)
    (hw : jointEnvelope (K := F) (fun z => ∃ t j a, (W t j).coeff a = z) G)
    (hpA : ∀ (ψ : F →+* ℂ) u m, ‖ψ ((q u).coeff m)‖ ≤ Real.exp H)
    (hwA : ∀ (ψ : F →+* ℂ) t j m, ‖ψ ((W t j).coeff m)‖ ≤ Real.exp G)
    (hG : 0 ≤ G)
    (hjet : ∀ x, chartKeep C 0 label x → ∀ j,
      algebraicJet (fun t => zeroWordD W t) (aeval (zeroTupleCoord C label x)) (X j) =
        letterCoordinates C 0 label i e Δ x j) :
    ∃ R : U × ((Fin l → ℕ) × ((Fin n ⊕ (Fin n × Fin n)) →₀ ℕ)) →
        MvPolynomial (Unit ⊕ (Option (Fin n) × ρ)) F,
    (∀ t, (R t).totalDegree ≤ A+J+(d+(A+J)*b)) ∧
    jointEnvelope (K := F) (fun z => ∃ t a, (R t).coeff a = z)
      (zeroDiscHeight ρ n l A J (zeroWordHeight (Unit ⊕ (Option (Fin n) × ρ)) l (A+J) d b H G)) ∧
    (∀ (ψ : F →+* ℂ) t m, ‖ψ ((R t).coeff m)‖ ≤ Real.exp
      (zeroDiscHeight ρ n l A J (zeroWordHeight (Unit ⊕ (Option (Fin n) × ρ)) l (A+J) d b H G))) ∧
    ∀ x z, (∃ u j m, (discLetter h C label i e Δ (q u) A J x j).coeff m = z) →
      z = 0 ∨ ∃ t, eval (zeroTupleCoord C label x) (R t) = z := by
  obtain ⟨P,hdeg,hcost,hmax,run⟩ := zeroWordSectionArch W q (A+J) d b H G hd he hc hw hpA hwA hG
  obtain ⟨W₁,hw₁,hwdeg,hwcost⟩ := zeroOtherDiscWeight ρ F h A J
  obtain ⟨hdeg',hcost'⟩ := zeroDiscCost h A J Sum.inl P _ _ _ hdeg hcost W₁ hw₁ hwdeg hwcost
  refine ⟨_,hdeg',hcost',zeroDiscArch h A J P _ hmax,?_⟩
  exact zeroDiscLetter h C label i e Δ q A J P (fun u k x hx => run u k _ _ (hjet x hx))

#print axioms zeroWordPresentationMax
end Q484.PositiveSection
