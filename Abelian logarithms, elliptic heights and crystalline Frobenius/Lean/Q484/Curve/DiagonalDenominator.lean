import Q484.Curve.DiagonalAffine

namespace Q484.Curve
open scoped TensorProduct
variable {F A K : Type} [Field F] [CommRing A] [IsDomain A] [Algebra F A]
  [Field K] [Algebra F K] [Algebra A K] [IsScalarTower F A K] [IsFractionRing A K]
  [IsAlgClosed F] [CharZero K]

theorem affine_diagonal_local (B : Type) [CommRing B] [Algebra (A ⊗[F] A) B]
    [Algebra F B] [IsScalarTower F (A ⊗[F] A) B]
    [IsLocalization.AtPrime B (affineDiagonal F A)] [IsLocalRing B] [IsNoetherianRing B]
    (hk : Algebra.trdeg F K ≤ 1) (D : Derivation F K K) (t : A)
    (ht : D (algebraMap A K t) = 1) :
    (affineDiagonal F A).map (algebraMap (A ⊗[F] A) B) ≤
      Ideal.span {algebraMap (A ⊗[F] A) B ((1 : A) ⊗ₜ[F] t - t ⊗ₜ[F] (1 : A))} := by
  let f := IsScalarTower.toAlgHom F (A ⊗[F] A) B
  have hu (a : A ⊗[F] A) (ha : affineMultiply F A a ≠ 0) : IsUnit (f a) :=
    IsLocalization.map_units B (⟨a,ha⟩ : (affineDiagonal F A).primeCompl)
  obtain ⟨p,hp⟩ := extend_affine_side K (f.comp (Algebra.TensorProduct.includeLeft :
      A →ₐ[F] A ⊗[F] A)) (fun a ha => hu (a ⊗ₜ[F] (1 : A)) (by simpa [affineMultiply]))
  obtain ⟨q,hq⟩ := extend_affine_side K (f.comp (Algebra.TensorProduct.includeRight :
      A →ₐ[F] A ⊗[F] A)) (fun a ha => hu ((1 : A) ⊗ₜ[F] a) (by simpa [affineMultiply]))
  have he (a : A) : algebraMap (A ⊗[F] A) B ((1 : A) ⊗ₜ[F] a - a ⊗ₜ[F] (1 : A)) =
      q (algebraMap A K a) - p (algebraMap A K a) := by
    rw [map_sub,hp,hq]
    rfl
  have hg : (affineDiagonal F A).map (algebraMap (A ⊗[F] A) B) =
      Ideal.span (Set.range fun x => q x - p x) := by
    rw [affineDiagonal_span, Ideal.map_span, ← Set.range_comp, ← fraction_difference_span (A := A)]
    exact congrArg Ideal.span (congrArg Set.range (funext he))
  have hj : (affineDiagonal F A).map (algebraMap (A ⊗[F] A) B) ≤ Ring.jacobson B := by
    rw [IsLocalization.AtPrime.map_eq_maximalIdeal (affineDiagonal F A) B,
      ← Ideal.jacobson_bot, IsLocalRing.jacobson_eq_maximalIdeal]
    exact bot_ne_top
  letI : Algebra K B := p.toRingHom.toAlgebra
  letI : IsScalarTower F K B := IsScalarTower.of_algebraMap_eq fun c => (p.commutes c).symm
  rw [he]
  exact diagonal_generator hk D (algebraMap A K t) ht q _ (IsNoetherian.noetherian _) hj hg

theorem affine_diagonal_denominator [IsNoetherianRing (A ⊗[F] A)]
    (hk : Algebra.trdeg F K ≤ 1) (D : Derivation F K K) (t : A)
    (ht : D (algebraMap A K t) = 1) :
    ∃ s : A ⊗[F] A, affineMultiply F A s ≠ 0 ∧ ∀ x ∈ affineDiagonal F A,
      (1 : A) ⊗ₜ[F] t - t ⊗ₜ[F] (1 : A) ∣ s*x := by
  let B := Localization.AtPrime (affineDiagonal F A)
  obtain ⟨s,hs⟩ := diagonal_spread (affineDiagonal F A).primeCompl _ (IsNoetherian.noetherian _) _
    (affine_diagonal_local B hk D t ht)
  exact ⟨s.val,s.property,hs⟩

end Q484.Curve
