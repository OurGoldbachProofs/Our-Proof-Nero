import Q484.Mixed.DirectionTranslate

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Readout
open Q484.Geometry Q484.Spread Q484.TangentBase MvPolynomial

set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

def SectionDirectionsL {K : Type} [Field K]
    {A : AbelianVariety K} {E : VectorExtension A} {ρ : Type} [Fintype ρ] {n : ℕ}
    {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ)
    (c : E.parameters (Fin n)) (good : chartGood c)
    (D : Fin n → Γ(E.total.left, C.U) → Γ(E.total.left, C.U)) : Prop :=
  (∀ i a b, D i (a*b) = D i a * b + a * D i b) ∧
  ∀ (L : Type) [NontriviallyNormedField L] [Algebra K L] (y : fieldRows E.total L)
    (hy : y.toMul.left (⊥ : PrimeSpectrum L) ∈ C.U) (s : Γ(E.total.left,C.U)) (i : Fin n),
    Lie.eval _ _ (baseTangentBasis L c good i)
      ((Q484.Mixed.translatedSectionChartL C y hy s).germ ()) =
    sectionValue C.U (D i s) y.toMul.left hy

theorem sectionPolynomialL {K : Type} [Field K]
    {A : AbelianVariety K} {E : VectorExtension A} {ρ : Type} [Fintype ρ] {n : ℕ}
    {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ) (hU : IsAffineOpen C.U)
    (c : E.parameters (Fin n)) (good : chartGood c)
    (gen : letI := (sectionConstants C).toAlgebra
           ∀ s : Γ(E.total.left,C.U), ∃ p : MvPolynomial ρ K, aeval C.coord p = s) :
    letI := (sectionConstants C).toAlgebra
    ∃ (D : Fin n → Derivation K Γ(E.total.left, C.U) Γ(E.total.left, C.U))
      (P : Fin n → ρ → MvPolynomial ρ K),
      (∀ i j, aeval C.coord (P i j) = D i (C.coord j)) ∧
      SectionDirectionsL (E := E) C c good (fun i => D i) ∧
      ∀ [Algebra K ℂ] (y : fieldRows E.total ℂ) (hy : y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ C.U)
        (s : Γ(E.total.left,C.U)) (i : Fin n),
        Lie.eval _ _ ((baseCoordinates ℂ c good).symm (Pi.single i 1))
          ((translatedSectionChart C y hy s).germ ()) =
        sectionValue C.U (D i s) y.toMul.left hy := by
  letI := (sectionConstants C).toAlgebra
  obtain ⟨D,hD⟩ := Q484.Mixed.sectionDirectionDerivationsL (E := E) C hU c good
  choose P hP using fun i j => gen (D i (C.coord j))
  refine ⟨D,P,hP,⟨?_,hD⟩,?_⟩
  · intro i a b
    change D i (a * b) = D i a * b + a * D i b
    rw [(D i).leibniz, smul_eq_mul, smul_eq_mul, mul_comm b, add_comm]
  · intro _ y hy s i
    have hw : baseTangentBasis ℂ c good i = (baseCoordinates ℂ c good).symm (Pi.single i 1) := by
      change (baseCoordinates ℂ c good).symm (Pi.basisFun ℂ (Fin n) i) = _
      rw [Pi.basisFun_apply]
    rw [← hw]
    exact hD ℂ y hy s i

end Q484.Readout

