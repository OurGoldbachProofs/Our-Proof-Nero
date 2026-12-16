import Q484.Height.ComplexTorsion
import Q484.Height.ComplexEmbedding
import Q484.Height.PeriodQuotient

namespace Q484.Height
open WeierstrassCurve.Affine
noncomputable section

variable {K : Type*} [Field K] (W : WeierstrassCurve.Affine K)
    (L : Type*) [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
    (exp : ℂ →+ Point ((W.baseChange L).baseChange ℂ)) (Λ : ℤ × ℤ →+ ℂ)
    (hexp : Function.Surjective exp) (hinj : Function.Injective Λ)
    (exactness : ∀ v, exp v = 0 ↔ ∃ z, Λ z = v)
    (N : ℕ) (hn : N ≠ 0)
    (ha : Nat.card (killedBy N (Point (W.baseChange L))) = N ^ 2)

def algebraicPeriodEquiv :
    killedBy N (Point (W.baseChange L)) ≃+
      killedBy N (Point ((W.baseChange L).baseChange ℂ)) :=
  complexTorsionEquiv N hn (complexPointEmbedding W L) (complexPointEmbedding_injective W L)
    ha (complexTorsion_card_of_basis N (periodBasis exp Λ hexp hinj exactness N hn) hn)

/-- The unique algebraic point over a divided complex period. -/
def algebraicPeriod : ℤ × ℤ →+ killedBy N (Point (W.baseChange L)) :=
  (algebraicPeriodEquiv W L exp Λ hexp hinj exactness N hn ha).symm.toAddMonoidHom.comp
    (periodProjection exp Λ exactness N hn)

theorem algebraicPeriod_complex (z : ℤ × ℤ) :
    complexPointEmbedding W L (algebraicPeriod W L exp Λ hexp hinj exactness N hn ha z).val =
      exp ((N : ℚ)⁻¹ • Λ z) :=
  congrArg Subtype.val ((algebraicPeriodEquiv W L exp Λ hexp hinj exactness N hn ha).apply_symm_apply
    (periodProjection exp Λ exactness N hn z))

theorem algebraicPeriod_surjective :
    Function.Surjective (algebraicPeriod W L exp Λ hexp hinj exactness N hn ha) :=
  (algebraicPeriodEquiv W L exp Λ hexp hinj exactness N hn ha).symm.surjective.comp
    (periodProjection_surjective exp Λ hexp exactness N hn)

theorem algebraicPeriod_ker (z : ℤ × ℤ) :
    algebraicPeriod W L exp Λ hexp hinj exactness N hn ha z = 0 ↔
      ∃ w : ℤ × ℤ, z = N • w := by
  rw [← periodProjection_ker exp Λ hinj exactness N hn z]
  let E := algebraicPeriodEquiv W L exp Λ hexp hinj exactness N hn ha
  change E.symm (periodProjection exp Λ exactness N hn z) = 0 ↔ _
  rw [← map_zero E.symm, E.symm.injective.eq_iff]

end
end Q484.Height
