import Q484.Crystal.TraceTransportDPSquare
import Q484.Crystal.TraceTransportPathBase

namespace Q484.Crystal
open Polynomial TrivSqZeroExt
noncomputable section
variable {R A A' M : Type*} [CommRing R] [CommRing A] [CommRing A']
  [Algebra R A] [Algebra R A'] [AddCommGroup M] [Module R M] [Module A M]
  [Module Aᵐᵒᵖ M] [IsCentralScalar A M] [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M]

def traceGraphAlg (d : Derivation R A M) : A →ₐ[R] TrivSqZeroExt A M where
  __ := splitGraph d
  commutes' r := TrivSqZeroExt.ext rfl (d.map_algebraMap r)

theorem trace_graph_alg_dp {J : Ideal R} {I : Ideal A}
    (g : DividedPowers J) (h : DividedPowers I)
    (base : I = J.map (algebraMap R A)) (pd : g.IsDPMorphism h (algebraMap R A))
    (d : Derivation R A M) :
    h.IsDPMorphism (splitPD h M) (traceGraphAlg d).toRingHom :=
  trace_transport_dp_square g h base pd d

def traceTruncBase (N : ℕ) (f : A →ₐ[R] A') :
    AdjoinRoot (X^N : A[X]) →ₐ[R] AdjoinRoot (X^N : A'[X]) :=
  AdjoinRoot.mapAlgHom f _ _ (by simp)

theorem trace_trunc_base_c (N : ℕ) (f : A →ₐ[R] A') (a : A) :
    traceTruncBase N f (algebraMap A (AdjoinRoot (X^N : A[X])) a) =
      algebraMap A' (AdjoinRoot (X^N : A'[X])) (f a) := by
  simp [traceTruncBase, AdjoinRoot.algebraMap_eq]

theorem trace_trunc_base_x (N : ℕ) (f : A →ₐ[R] A') :
    traceTruncBase N f (AdjoinRoot.root (X^N : A[X])) = AdjoinRoot.root (X^N : A'[X]) := by
  simp only [traceTruncBase, AdjoinRoot.coe_mapAlgHom, AdjoinRoot.map_root]

end
end Q484.Crystal
