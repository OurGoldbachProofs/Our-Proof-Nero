import Q484.Local.DiscJet
import Q484.Local.WeightedLetterIdentity

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.Local
open Q484.Readout Q484.Geometry Q484.Arch Q484.Spread MvPolynomial
noncomputable section

variable {K F L : Type} [Field K] [Field F] [Field L] [Algebra K F]
    {V : AbelianVariety K} {E : VectorExtension V} {ρ : Type} [Fintype ρ]
    {n N l : ℕ} [NeZero N] {base : fieldSource K ⟶ E.total}
    (h : Fin l ≃ Unit ⊕ (Option (Fin n) × Fin n))
    (C : RegularChart E.total base ρ)
    (label : (Fin n → ZMod N) →+ fieldRows E.total F)
    (i : Fin l) (e : Option (Fin n) → Fin n ↪ Fin l)
    (Δ : Fin n → Γ(E.total.left,C.U) → Γ(E.total.left,C.U))
    (q : MvPolynomial (Unit ⊕ (Option (Fin n) × ρ)) F)
    (A J : ℕ) (x : FullGrid (Fin n) N) (j : Fin l → ℕ)

def discLetter : MvPolynomial (Fin n ⊕ (Fin n × Fin n)) F :=
  if chartKeep C 0 label x then
    discJet h ((x.1.val : F)/N) A J (letterCoeff q (letterCoordinates C 0 label i e Δ x)) j
  else 0

theorem discLetter_map (φ : F →+* L) :
    MvPolynomial.map φ (discLetter h C label i e Δ q A J x j) =
      if chartKeep C 0 label x then
        discJet h ((x.1.val : L)/N) A J
          (φ ∘ letterCoeff q (letterCoordinates C 0 label i e Δ x)) j
      else 0 := by
  unfold discLetter
  split <;> simp only [discJet_map, map_div₀, map_natCast, map_zero]

theorem discLetter_eval (v : Fin n → F) :
    eval (discParameter v) (discLetter h C label i e Δ q A J x j) =
      if chartKeep C 0 label x then
        ∑ k ∈ discIndices l (A+J), ∑ a ∈ discIndices n A,
          letterCoeff q (letterCoordinates C 0 label i e Δ x) k *
            ((∏ u, discAtIdentity h ((x.1.val : F)/N) v u ^ k u).coeff (discIndex j a) *
              ∏ u, v u ^ a u)
      else 0 := by
  unfold discLetter
  split <;> simp only [discJet_eval, map_zero]

theorem discLetter_map_eval (φ : F →+* L) (v : Fin n → L) :
    eval (discParameter v) (MvPolynomial.map φ (discLetter h C label i e Δ q A J x j)) =
      if chartKeep C 0 label x then
        ∑ k ∈ discIndices l (A+J), ∑ a ∈ discIndices n A,
          φ (letterCoeff q (letterCoordinates C 0 label i e Δ x) k) *
            ((∏ u, discAtIdentity h ((x.1.val : L)/N) v u ^ k u).coeff (discIndex j a) *
              ∏ u, v u ^ a u)
      else 0 := by
  rw [discLetter_map]
  split <;> simp only [discJet_eval, Function.comp_apply, map_zero]

end
end Q484.Local
