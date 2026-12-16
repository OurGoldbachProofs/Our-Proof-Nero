import Q484.Local.DiscExpansion
import Q484.Local.DiscLetter

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.Readout
open Q484.Local Q484.Geometry Q484.Arch Q484.Spread MvPolynomial

theorem nodeDiscMap {K F : Type} [Field K] [Field F] [Algebra K F]
    {V : AbelianVariety K} {E : VectorExtension V} {ρ : Type} [Fintype ρ]
    {n N l : ℕ} [NeZero N] {base : fieldSource K ⟶ E.total}
    (h : Fin l ≃ Unit ⊕ (Option (Fin n) × Fin n))
    (C : RegularChart E.total base ρ)
    (label : (Fin n → ZMod N) →+ fieldRows E.total F)
    (i : Fin l) (e : Option (Fin n) → Fin n ↪ Fin l)
    (Δ : Fin n → Γ(E.total.left,C.U) → Γ(E.total.left,C.U))
    (q : MvPolynomial (Unit ⊕ (Option (Fin n) × ρ)) F)
    (A J : ℕ) (x : FullGrid (Fin n) N) (j : Fin l → ℕ)
    (ψ : F →+* ℂ) (y : Fin n → ℂ) (hj : (∑ u, j u) ≤ J) :
    eval (discParameter y) (MvPolynomial.map ψ (discLetter h C label i e Δ q A J x j)) =
      if chartKeep C 0 label x then
        ∑ a ∈ discIndices n A, discExpansion h ((x.1.val : ℂ)/N) y
          (ψ ∘ letterCoeff q (letterCoordinates C 0 label i e Δ x)) j a *
            ∏ u, y u ^ a u
      else 0 := by
  rw [discLetter_map]
  split
  · exact discJet_truncate h _ y _ j A J hj
  · exact map_zero _

theorem nodeDiscMap_eval {K F : Type} [Field K] [Field F] [Algebra K F]
    {V : AbelianVariety K} {E : VectorExtension V} {ρ : Type} [Fintype ρ]
    {n N l : ℕ} [NeZero N] {base : fieldSource K ⟶ E.total}
    (h : Fin l ≃ Unit ⊕ (Option (Fin n) × Fin n))
    (C : RegularChart E.total base ρ)
    (label : (Fin n → ZMod N) →+ fieldRows E.total F)
    (i : Fin l) (e : Option (Fin n) → Fin n ↪ Fin l)
    (Δ : Fin n → Γ(E.total.left,C.U) → Γ(E.total.left,C.U))
    (q : MvPolynomial (Unit ⊕ (Option (Fin n) × ρ)) F)
    (A J : ℕ) (x : FullGrid (Fin n) N) (j : Fin l → ℕ)
    (ψ : F →+* ℂ) (y : Fin n → F) (hj : (∑ u, j u) ≤ J) :
    ψ (eval (discParameter y) (discLetter h C label i e Δ q A J x j)) =
      if chartKeep C 0 label x then
        ∑ a ∈ discIndices n A, discExpansion h ((x.1.val : ℂ)/N) (ψ ∘ y)
          (ψ ∘ letterCoeff q (letterCoordinates C 0 label i e Δ x)) j a *
            ∏ u, (ψ ∘ y) u ^ a u
      else 0 := by
  rw [← nodeDiscMap h C label i e Δ q A J x j ψ (ψ ∘ y) hj]
  have he (p : MvPolynomial (Fin n ⊕ (Fin n × Fin n)) F) :
      ψ (eval (discParameter y) p) =
        eval (discParameter (ψ ∘ y)) (MvPolynomial.map ψ p) := by
    induction p using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p u hp =>
      simp only [map_mul, hp, eval_X, map_X]
      rcases u with u | ⟨u, v⟩
      · rfl
      · simp [discParameter, apply_ite ψ]
  exact he _

end Q484.Readout
