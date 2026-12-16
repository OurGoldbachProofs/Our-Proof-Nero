import Q484.PositiveSection.ZeroDiscLetter
import Q484.PositiveSection.ZeroDiscCost
import Q484.PositiveSection.ZeroOtherDiscWeight

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj Classical
namespace Q484.PositiveSection
open Q484.Local Q484.Readout Q484.Geometry Q484.Arch Q484.Spread MvPolynomial
set_option maxHeartbeats 2200000

noncomputable def zeroDiscHeight (ρ : Type) [Fintype ρ] (n l A J : ℕ) (H : ℝ) : ℝ :=
  Real.log ((2*(n:ℝ)+3)^(A+J)) + H +
    Real.log (((Fintype.card (↥(discIndices l (A+J)) × ↥(discIndices n A)) : ℝ) + 1) *
      (((A+J : ℕ) : ℝ) + 1)^Fintype.card (Unit ⊕ (Option (Fin n) × ρ)))

theorem zeroDiscPresentation {K F U : Type} [Field K] [Field F] [Algebra K F] [NumberField F]
    {V : AbelianVariety K} {E : VectorExtension V} {ρ : Type} [Fintype ρ]
    {n N l : ℕ} [NeZero N] {base : fieldSource K ⟶ E.total}
    (h : Fin l ≃ Unit ⊕ (Option (Fin n) × Fin n))
    (C : RegularChart E.total base ρ)
    (label : (Fin n → ZMod N) →+ fieldRows E.total F)
    (i : Fin l) (e : Option (Fin n) → Fin n ↪ Fin l)
    (Δ : Fin n → Γ(E.total.left,C.U) → Γ(E.total.left,C.U))
    (q : U → MvPolynomial (Unit ⊕ (Option (Fin n) × ρ)) F)
    (A J : ℕ)
    (P : U → ↥(discIndices l (A+J)) → MvPolynomial (Unit ⊕ (Option (Fin n) × ρ)) F)
    (d : ℕ) (H : ℝ)
    (hd : ∀ u k, (P u k).totalDegree ≤ d)
    (hc : jointEnvelope (K := F) (fun z => ∃ u k a, (P u k).coeff a = z) H)
    (hp : ∀ u k x, chartKeep C 0 label x → eval (zeroTupleCoord C label x) (P u k) =
      letterCoeff (q u) (letterCoordinates C 0 label i e Δ x) k.val) :
    ∃ R : U × ((Fin l → ℕ) × ((Fin n ⊕ (Fin n × Fin n)) →₀ ℕ)) →
        MvPolynomial (Unit ⊕ (Option (Fin n) × ρ)) F,
    (∀ t, (R t).totalDegree ≤ A+J+d) ∧
    jointEnvelope (K := F) (fun z => ∃ t a, (R t).coeff a = z) (zeroDiscHeight ρ n l A J H) ∧
    ∀ x z, (∃ u j b, (discLetter h C label i e Δ (q u) A J x j).coeff b = z) →
      z = 0 ∨ ∃ t, eval (zeroTupleCoord C label x) (R t) = z := by
  obtain ⟨W,hw,hwdeg,hwcost⟩ := zeroOtherDiscWeight ρ F h A J
  obtain ⟨hdeg,hcost⟩ := zeroDiscCost h A J Sum.inl P d H _ hd hc W hw hwdeg hwcost
  exact ⟨_,hdeg,hcost,zeroDiscLetter h C label i e Δ q A J P hp⟩

#print axioms zeroDiscPresentation
end Q484.PositiveSection
