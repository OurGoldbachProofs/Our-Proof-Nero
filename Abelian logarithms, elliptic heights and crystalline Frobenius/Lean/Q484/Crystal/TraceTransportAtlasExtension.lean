import Q484.Crystal.TraceTransportAtlasCover
namespace Q484.Crystal
open Polynomial KaehlerDifferential
universe u
variable {R B T U S : Type u} [CommRing R] [CommRing B] [CommRing T] [CommRing U]
  [CommRing S] [Algebra R B] [Algebra R T] [Algebra R U] [Algebra R S]
  [Algebra B T] [IsScalarTower R B T] [Algebra U S] [IsScalarTower R U S]
  {L J : Type*} {N : ℕ}

variable {E : PrimitiveSystem R B U L} {F : PrimitiveSystem R T S J}
  {I : Ideal U} {K : Ideal S} {h : DividedPowers I} {k : DividedPowers K}
  {pos : 0 < N} {hN : (N : U) = 0} {hN' : (N : S) = 0}

theorem trace_chart_square_of_plane
    (P : TraceChartSystem E I h pos hN) (Q : TraceChartSystem F K k pos hN')
    (l : L → J) (pd : h.IsDPMorphism k (algebraMap U S))
    (x y : B) (a b : L → U)
    (coord : ∀ i, let c := algebraMap U (AdjoinRoot (X^N : U[X]))
                  c (b i)*(P.atlas.path i x-c (P.atlas.f i x))-
                    c (a i)*(P.atlas.path i y-c (P.atlas.f i y)) = AdjoinRoot.root _)
    (points : ∀ i, Q.atlas.f (l i) (algebraMap B T x) = algebraMap U S (P.atlas.f i x) ∧
      Q.atlas.f (l i) (algebraMap B T y) = algebraMap U S (P.atlas.f i y))
    (σ : L → AdjoinRoot (X^N : S[X]) →ₐ[S] AdjoinRoot (X^N : S[X]))
    (square : ∀ i, (Q.atlas.path (l i)).comp (IsScalarTower.toAlgHom R B T) =
      ((σ i).restrictScalars R).comp
        ((traceTruncBase N (IsScalarTower.toAlgHom R U S)).comp (P.atlas.path i))) :
    Nonempty (TraceChartSquare P Q l) := by
  refine ⟨⟨pd,σ,?_,square⟩⟩
  intro i j
  let f := IsScalarTower.toAlgHom R U S
  have eq (z : B) : σ i (traceTruncBase N f (P.atlas.path i z)) =
      Q.atlas.path (l i) (algebraMap B T z) := (DFunLike.congr_fun (square i) z).symm
  have e := coord i
  dsimp only at e
  rw [← trace_trunc_base_x N f, ← e]
  simp only [map_sub,map_mul,trace_trunc_base_c,AlgHom.commutes,
    Algebra.algebraMap_self_apply,eq,Q.atlas.target,P.atlas.target,(points j).1,(points j).2]
  rfl

end Q484.Crystal
