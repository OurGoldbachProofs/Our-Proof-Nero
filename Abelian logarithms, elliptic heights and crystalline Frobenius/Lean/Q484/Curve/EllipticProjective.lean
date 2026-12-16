import Mathlib

namespace Q484.Curve
open WeierstrassCurve WeierstrassCurve.Projective
noncomputable section

variable {F : Type*} [Field F] (W : WeierstrassCurve.Projective F)

abbrev ellipticTriple := {P : Fin 3 → F // P ≠ 0 ∧ W.Equation P}

variable [W.IsElliptic]

theorem ellipticTriple_iff (P : Fin 3 → F) :
    W.Nonsingular P ↔ P ≠ 0 ∧ W.Equation P := by
  constructor
  · intro h
    refine ⟨?_, h.1⟩
    intro e
    subst P
    exact Y_ne_zero_of_Z_eq_zero h rfl rfl
  · rintro ⟨hne, he⟩
    by_cases hz : P 2 = 0
    · have hx := X_eq_zero_of_Z_eq_zero he hz
      have hy : P 1 ≠ 0 := by
        intro h
        apply hne
        funext i
        fin_cases i
        · exact hx
        · exact h
        · exact hz
      exact (nonsingular_of_Z_eq_zero hz).mpr ⟨he, Or.inr (by simp [hx, hy])⟩
    · exact (nonsingular_of_Z_ne_zero hz).mpr
        (Affine.equation_iff_nonsingular.mp ((equation_of_Z_ne_zero hz).mp he))

variable [DecidableEq F]

def tripleToAffine (P : ellipticTriple W) : W.toAffine.Point :=
  Point.toAffineAddEquiv W (Point.mk (point := ⟦P.val⟧)
    ((ellipticTriple_iff W P.val).mpr P.property))

theorem tripleToAffine_surjective : Function.Surjective (tripleToAffine W) := by
  intro p
  obtain ⟨a, rfl⟩ := (Point.toAffineAddEquiv W).surjective p
  obtain ⟨P, hP⟩ := Quotient.exists_rep a.point
  have hc := a.nonsingular
  rw [← hP] at hc
  refine ⟨⟨P, (ellipticTriple_iff W P).mp hc⟩, ?_⟩
  unfold tripleToAffine
  exact congrArg (Point.toAffineAddEquiv W) (Point.ext hP)

theorem tripleToAffine_eq_iff (P Q : ellipticTriple W) :
    tripleToAffine W P = tripleToAffine W Q ↔ ∃ u : Fˣ, u • Q.val = P.val := by
  unfold tripleToAffine
  rw [(Point.toAffineAddEquiv W).injective.eq_iff, Point.ext_iff]
  exact ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

def tripleScaling : Setoid (ellipticTriple W) :=
  Setoid.comap Subtype.val (MulAction.orbitRel Fˣ (Fin 3 → F))

def ellipticTripleEquiv : Quotient (tripleScaling W) ≃ W.toAffine.Point :=
  Equiv.ofBijective (Quotient.lift (tripleToAffine W)
    (fun P Q h => (tripleToAffine_eq_iff W P Q).mpr h)) (by
      constructor
      · intro p q
        induction p using Quotient.inductionOn with
        | _ P =>
          induction q using Quotient.inductionOn with
          | _ Q =>
            exact fun h => Quotient.sound ((tripleToAffine_eq_iff W P Q).mp h)
      · intro p
        obtain ⟨P, hP⟩ := tripleToAffine_surjective W p
        exact ⟨Quotient.mk (tripleScaling W) P, hP⟩)

end
end Q484.Curve
