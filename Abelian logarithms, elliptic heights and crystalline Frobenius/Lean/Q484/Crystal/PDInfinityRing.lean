import Q484.Crystal.PDInfinity

namespace Q484.Crystal
noncomputable section
open Polynomial KaehlerDifferential
variable {R : Type*} [CommRing R] (V : WeierstrassCurve.Affine R)
    (A : Type*) [CommRing A] [Algebra R A] [Algebra (pdInfinityRing V) A]
    [IsScalarTower R (pdInfinityRing V) A]

abbrev pdInfX := algebraMap (pdInfinityRing V) A (AdjoinRoot.of (pdInfinityPolynomial V) X)
abbrev pdInfZ := algebraMap (pdInfinityRing V) A (AdjoinRoot.root (pdInfinityPolynomial V))

theorem pdInfEquation : pdInfinityEq V (pdInfX V A) (pdInfZ V A) = 0 := by
  let i := IsScalarTower.toAlgHom R (pdInfinityRing V) A
  have eq : i.comp (AdjoinRoot.ofAlgHom R (pdInfinityPolynomial V)) = aeval (pdInfX V A) :=
    Polynomial.algHom_ext (aeval_X _).symm
  have he := congrArg (algebraMap (pdInfinityRing V) A)
    (AdjoinRoot.eval₂_root (pdInfinityPolynomial V))
  rw [hom_eval₂,map_zero] at he
  change (pdInfinityPolynomial V).eval₂
    (i.comp (AdjoinRoot.ofAlgHom R (pdInfinityPolynomial V))).toRingHom
    (pdInfZ V A) = 0 at he
  rw [eq,pdInfinity_eval] at he
  exact he

theorem pdInfLocGen (M : Submonoid (pdInfinityRing V)) [IsLocalization M A] :
    ∀ z : A, ∃ t ∈ Algebra.adjoin R ({pdInfX V A,pdInfZ V A} : Set A),
      IsUnit t ∧ z*t ∈ Algebra.adjoin R ({pdInfX V A,pdInfZ V A} : Set A) := by
  let i := IsScalarTower.toAlgHom R (pdInfinityRing V) A
  let u := pdInfX V A
  let v := pdInfZ V A
  let S := Algebra.adjoin R ({u,v} : Set A)
  have eq : i.comp (AdjoinRoot.ofAlgHom R (pdInfinityPolynomial V)) = aeval u :=
    Polynomial.algHom_ext (aeval_X u).symm
  have mem (p : R[X]) : i (AdjoinRoot.of (pdInfinityPolynomial V) p) ∈ S := by
    change (i.comp (AdjoinRoot.ofAlgHom R (pdInfinityPolynomial V))) p ∈ S
    rw [eq]
    exact Algebra.adjoin_mono (show ({u} : Set A) ⊆ {u,v} by simp)
      (aeval_mem_adjoin_singleton R u)
  have image (a : pdInfinityRing V) : i a ∈ S := by
    induction a using AdjoinRoot.induction_on with
    | ih p =>
      induction p using Polynomial.induction_on' with
      | add p q hp hq =>
        rw [map_add,map_add]
        exact S.add_mem hp hq
      | monomial n c =>
        rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,map_mul,map_pow]
        exact S.mul_mem (mem c) (S.pow_mem (show v ∈ S from Algebra.subset_adjoin (by simp)) n)
  intro z
  obtain ⟨⟨a,b⟩,h⟩ := IsLocalization.surj M z
  refine ⟨algebraMap (pdInfinityRing V) A b.val,image b.val,IsLocalization.map_units A b,?_⟩
  change z * algebraMap (pdInfinityRing V) A b.val = algebraMap (pdInfinityRing V) A a at h
  rw [h]
  exact image a

def pdInfPartial := pdInfinityFz V (pdInfX V (pdInfinityRing V)) (pdInfZ V (pdInfinityRing V))

theorem pdInfUnit [IsLocalization.Away (pdInfPartial V) A] :
    IsUnit (pdInfinityFz V (pdInfX V A) (pdInfZ V A)) := by
  have h := IsLocalization.map_units A
    (⟨pdInfPartial V,1,pow_one _⟩ : Submonoid.powers (pdInfPartial V))
  change IsUnit (algebraMap (pdInfinityRing V) A (pdInfPartial V)) at h
  simp only [pdInfPartial,pdInfinityFz,map_sub,map_add,map_mul,map_pow,map_ofNat,map_one,
    ← IsScalarTower.algebraMap_apply] at h
  exact h

theorem pdInfAwayGen [IsLocalization.Away (pdInfPartial V) A] :
    ∀ w : KaehlerDifferential R A, ∃ c : A, c • D R A (pdInfX V A) = w :=
  pdInfinity_gen V _ _ (pdInfEquation V A)
    (pdInfLocGen V A (Submonoid.powers (pdInfPartial V))) (pdInfUnit V A)

end
end Q484.Crystal
