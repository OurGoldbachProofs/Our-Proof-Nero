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

include hf params square in
theorem TracePathAtlas.restrict_integral (i j : L) (w : Ω[B⁄R]) :
    Q.integral k pos hN' (l i) (l j) (KaehlerDifferential.map R R B T w) =
    algebraMap U S (P.integral h pos hN i j w) := by
  let f := IsScalarTower.toAlgHom R U S
  have e := trace_path_integral_restrict_change h k pos hN hN' f (traceTruncBase N f)
    hf (trace_trunc_base_c N f) (trace_trunc_base_x N f) I.zero_mem (P.mem i j)
    (P.path i) (Q.path (l i)) (σ i) (Q.ev (l i) (l i)) (Q.ev (l i) (l j))
    (Q.mem _ _) (Q.mem _ _) (by rw [params,P.zero,map_zero,map_zero])
    (params i j) (square i) w
  rw [Q.zero] at e
  exact e.symm

end Q484.Crystal
