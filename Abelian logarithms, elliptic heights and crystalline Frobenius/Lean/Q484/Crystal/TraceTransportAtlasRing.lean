import Q484.Crystal.TraceTransportAtlasBase
import Q484.Crystal.TraceTransportTruncRestriction

namespace Q484.Crystal
open Polynomial KaehlerDifferential
universe u
variable {R B T U S : Type u} [CommRing R] [CommRing B] [CommRing T] [CommRing U]
  [CommRing S] [Algebra R B] [Algebra R T] [Algebra R U] [Algebra R S]
  [Algebra B T] [IsScalarTower R B T] [Algebra U S] [IsScalarTower R U S]
  {L J : Type*} {I : Ideal U} {K : Ideal S} {N : ℕ}
  (P : TracePathAtlas R U B I N L) (Q : TracePathAtlas R S T K N J)
  (h : DividedPowers I) (k : DividedPowers K)
  (pos : 0 < N) (hN : (N : U) = 0) (hN' : (N : S) = 0)
  (hf : h.IsDPMorphism k (algebraMap U S)) (l : L → J)
  (σ : L → AdjoinRoot (X^N : S[X]) →ₐ[S] AdjoinRoot (X^N : S[X]))
  (params : ∀ i j, Q.ev (l i) (l j) (σ i (AdjoinRoot.root _)) =
    algebraMap U S (P.ev i j (AdjoinRoot.root _)))
  (square : ∀ i, (Q.path (l i)).comp (IsScalarTower.toAlgHom R B T) =
    ((σ i).restrictScalars R).comp
      ((traceTruncBase N (IsScalarTower.toAlgHom R U S)).comp (P.path i)))

include params in
theorem TracePathAtlas.restrict_eval (i j : L) (z : AdjoinRoot (X^N : U[X])) :
    Q.ev (l i) (l j) (σ i (traceTruncBase N (IsScalarTower.toAlgHom R U S) z)) =
      algebraMap U S (P.ev i j z) := by
  induction z using AdjoinRoot.induction_on with
  | ih p =>
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, hp, hq]
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_X]
      change Q.ev (l i) (l j) (σ i (traceTruncBase N (IsScalarTower.toAlgHom R U S)
        (algebraMap U _ a * AdjoinRoot.root (X^N : U[X]) ^ n))) =
          algebraMap U S (P.ev i j (algebraMap U _ a * AdjoinRoot.root (X^N : U[X]) ^ n))
      simp only [map_mul, map_pow, trace_trunc_base_c, trace_trunc_base_x,
        AlgHom.commutes, Algebra.algebraMap_self_apply, params]
      rfl

include params square in
theorem TracePathAtlas.restrict_ring (i : L) (x : B) :
    Q.f (l i) (algebraMap B T x) = algebraMap U S (P.f i x) := by
  have e : Q.path (l i) (algebraMap B T x) =
      σ i (traceTruncBase N (IsScalarTower.toAlgHom R U S) (P.path i x)) :=
    DFunLike.congr_fun (square i) x
  rw [← Q.target (l i) (l i), e, P.restrict_eval Q l σ params i i, P.target]

end Q484.Crystal
