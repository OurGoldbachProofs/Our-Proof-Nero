import Q484.Crystal.PDInfinityRing

namespace Q484.Crystal
open Polynomial

theorem trace_infinity_surj {k : Type*} [CommRing k] (E : WeierstrassCurve.Affine k)
    {A : Type*} [CommRing A] [Algebra k A] (φ : pdInfinityRing E →ₐ[k] A)
    (hφ : Function.Surjective φ) :
    Algebra.adjoin k ({φ (AdjoinRoot.of (pdInfinityPolynomial E) X),
      φ (AdjoinRoot.root (pdInfinityPolynomial E))} : Set A) = ⊤ ∧
    pdInfinityEq E (φ (AdjoinRoot.of (pdInfinityPolynomial E) X))
      (φ (AdjoinRoot.root (pdInfinityPolynomial E))) = 0 := by
  let x := φ (AdjoinRoot.of (pdInfinityPolynomial E) X)
  let z := φ (AdjoinRoot.root (pdInfinityPolynomial E))
  let S := Algebra.adjoin k ({x,z} : Set A)
  have eq : φ.comp (AdjoinRoot.ofAlgHom k (pdInfinityPolynomial E)) = aeval x :=
    Polynomial.algHom_ext (aeval_X x).symm
  constructor
  · have mem (p : k[X]) : φ (AdjoinRoot.of (pdInfinityPolynomial E) p) ∈ S := by
      change (φ.comp (AdjoinRoot.ofAlgHom k (pdInfinityPolynomial E))) p ∈ S
      rw [eq]
      exact Algebra.adjoin_mono (show ({x} : Set A) ⊆ {x,z} by simp)
        (aeval_mem_adjoin_singleton k x)
    apply top_unique
    intro a ha
    clear ha
    obtain ⟨b,rfl⟩ := hφ a
    change φ b ∈ S
    induction b using AdjoinRoot.induction_on with
    | ih p =>
      induction p using Polynomial.induction_on' with
      | add p q hp hq =>
        rw [map_add,map_add]
        exact S.add_mem hp hq
      | monomial n c =>
        rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,map_mul,map_pow]
        exact S.mul_mem (mem c) (S.pow_mem (show z ∈ S from Algebra.subset_adjoin (by simp)) n)
  · have he := congrArg φ.toRingHom (AdjoinRoot.eval₂_root (pdInfinityPolynomial E))
    rw [hom_eval₂,map_zero] at he
    change (pdInfinityPolynomial E).eval₂
      (φ.comp (AdjoinRoot.ofAlgHom k (pdInfinityPolynomial E))).toRingHom z = 0 at he
    rw [eq,pdInfinity_eval] at he
    exact he

end Q484.Crystal

