import Q484.Projection.Combine

namespace Q484.Projection
open MvPolynomial Q484.PositiveSection
private theorem polynomial_normal (F σ : Type) [Field F] :
    IsIntegrallyClosed (MvPolynomial σ F) := UniqueFactorizationMonoid.instIsIntegrallyClosed

attribute [local instance] FractionRing.liftAlgebra
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

private theorem fraction_separable (R B : Type) [CommRing R] [IsDomain R] [CharZero R]
    [CommRing B] [IsDomain B] [Algebra R B] [FaithfulSMul R B] [Module.Finite R B] :
    Algebra.IsSeparable (FractionRing R) (FractionRing B) := by
  have : FiniteDimensional (FractionRing R) (FractionRing B) := (fractionTower R B).2.2
  infer_instance

variable {B I : Type} [CommRing B] [Fintype I]

theorem fixed_chart (F : Type) [Field F] [CharZero F] [IsDomain B]
    [Algebra F B] [Algebra.FiniteType F B] (z : I → B) :
    ∃ (d n : ℕ) (t : Fin d → B) (w : Fin n → B) (δ : B), δ ≠ 0 ∧
      Function.Surjective (aeval (R := F) (Sum.elim
        (fun i => algebraMap B (Localization.Away δ) (t i))
        (Sum.elim (fun i => algebraMap B (Localization.Away δ) (w i))
          (fun _ : Unit => IsLocalization.Away.invSelf δ)))) ∧
      SectionBounds F z t w δ := by
  obtain ⟨d, n, alg, tower, faithful, finite, b, w, A, hw, hd, hA⟩ := fixed_data F B
  have : IsScalarTower (MvPolynomial (Fin d) F) B (FractionRing B) :=
    (fractionTower (MvPolynomial (Fin d) F) B).1
  have : IsScalarTower (MvPolynomial (Fin d) F)
      (FractionRing (MvPolynomial (Fin d) F)) (FractionRing B) :=
    (fractionTower (MvPolynomial (Fin d) F) B).2.1
  have : FiniteDimensional (FractionRing (MvPolynomial (Fin d) F)) (FractionRing B) :=
    (fractionTower (MvPolynomial (Fin d) F) B).2.2
  refine ⟨d, n, fun i => algebraMap (MvPolynomial (Fin d) F) B (X i), w,
    algebraMap (MvPolynomial (Fin d) F) B A.det, ?_, ?_⟩
  · intro h
    apply hd
    apply FaithfulSMul.algebraMap_injective (MvPolynomial (Fin d) F) B
    exact h.trans (map_zero _).symm
  · have : IsIntegrallyClosed (MvPolynomial (Fin d) F) := polynomial_normal F (Fin d)
    have : Algebra.IsSeparable (FractionRing (MvPolynomial (Fin d) F)) (FractionRing B) :=
      fraction_separable (MvPolynomial (Fin d) F) B
    have hh := combine_chart (F := F) (B := B) (σ := Fin d) (ι := Fin n)
      (K := FractionRing (MvPolynomial (Fin d) F)) (L := FractionRing B) z b w hw A hA
    exact hh

end Q484.Projection
