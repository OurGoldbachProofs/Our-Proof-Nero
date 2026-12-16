import Q484.Crystal.PDOverlapForms

namespace Q484.Crystal
open KaehlerDifferential
variable {R : Type*} [CommRing R] (V : WeierstrassCurve.Affine R)
    (A B : Type*) [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    [Algebra V.CoordinateRing A] [IsScalarTower R V.CoordinateRing A]
    [Algebra (pdInfinityRing V) B] [IsScalarTower R (pdInfinityRing V) B]
    [IsLocalization.Away (AdjoinRoot.root V.polynomial) A]
    [IsLocalization.Away (AdjoinRoot.root (pdInfinityPolynomial V)) B]

theorem pdOverlapForms :
    ∃ (e : A ≃ₐ[R] B) (F : KaehlerDifferential R A ≃ₗ[R] KaehlerDifferential R B),
      e (pdLocX V A) = pdInfX V B * e (pdLocY V A) ∧
      pdInfZ V B * e (pdLocY V A) = 1 ∧
      e.symm (pdInfX V B) = pdLocX V A * e.symm (pdInfZ V B) ∧
      pdLocY V A * e.symm (pdInfZ V B) = 1 ∧
      (∀ a, F (D R A a) = D R B (e a)) ∧
      (∀ a w, F (a • w) = e a • F w) ∧
      F (D R A (pdLocX V A)) =
        e (pdLocY V A) • D R B (pdInfX V B) -
          (pdInfX V B * e (pdLocY V A)^2) • D R B (pdInfZ V B) ∧
      F (D R A (pdLocY V A)) = -(e (pdLocY V A)^2 • D R B (pdInfZ V B)) ∧
      F.symm (D R B (pdInfX V B)) =
        e.symm (pdInfZ V B) • D R A (pdLocX V A) -
          (pdLocX V A * e.symm (pdInfZ V B)^2) • D R A (pdLocY V A) ∧
      F.symm (D R B (pdInfZ V B)) = -(e.symm (pdInfZ V B)^2 • D R A (pdLocY V A)) := by
  obtain ⟨e,hx,hy,hu,hz⟩ := pdOverlapEquiv V A B
  obtain ⟨h₁,h₂⟩ := pdFormsEquiv_quotient e _ _ _ _ hx hy
  exact ⟨e,pdFormsEquiv e,hx,hy,hu,hz,pdFormsEquiv_D e,pdPull_smul e.toAlgHom,h₁,h₂,
    pdFormsEquiv_quotient e.symm _ _ _ _ hu hz⟩

end Q484.Crystal
