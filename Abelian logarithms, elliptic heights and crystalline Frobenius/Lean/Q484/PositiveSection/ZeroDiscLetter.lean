import Q484.Local.DiscLetter
import Q484.PositiveSection.ZeroDiscEval
import Q484.PositiveSection.ZeroTupleCoord

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.PositiveSection
open Q484.Local Q484.Readout Q484.Geometry Q484.Arch Q484.Spread MvPolynomial
set_option maxHeartbeats 1800000

theorem zeroDiscLetter {K F U : Type} [Field K] [Field F] [Algebra K F]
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
    (hp : ∀ u k x, chartKeep C 0 label x → eval (zeroTupleCoord C label x) (P u k) =
      letterCoeff (q u) (letterCoordinates C 0 label i e Δ x) k.val) :
    let R := fun t : U × ((Fin l → ℕ) × ((Fin n ⊕ (Fin n × Fin n)) →₀ ℕ)) =>
      zeroDiscPoly h A J Sum.inl (P t.1) t.2.1 t.2.2
    ∀ x z, (∃ u j b, (discLetter h C label i e Δ (q u) A J x j).coeff b = z) →
      z = 0 ∨ ∃ t, eval (zeroTupleCoord C label x) (R t) = z := by
  rintro R x _ ⟨u,j,b,rfl⟩
  by_cases hx : chartKeep C 0 label x
  · right
    refine ⟨⟨u,j,b⟩,?_⟩
    have hfirst : zeroTupleCoord C label x (Sum.inl ()) = (x.1.val : F) / N := by
      rw [zeroTupleCoord,dif_pos hx]
      rfl
    have hh := zeroDiscEval h A J Sum.inl (P u) j b (zeroTupleCoord C label x)
      (letterCoeff (q u) (letterCoordinates C 0 label i e Δ x)) (fun k => hp u k x hx)
    rw [hfirst] at hh
    rw [discLetter,if_pos hx]
    exact hh
  · left
    simp [discLetter,hx]

#print axioms zeroDiscLetter
end Q484.PositiveSection

