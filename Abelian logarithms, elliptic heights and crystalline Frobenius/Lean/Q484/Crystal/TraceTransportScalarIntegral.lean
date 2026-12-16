import Q484.Crystal.TraceTransportPathScalarLength
import Q484.Crystal.TraceTransportRealized
import Q484.Crystal.PDEnvelope

namespace Q484.Crystal
open KaehlerDifferential
universe u
variable {R R' A A' : Type u} [CommRing R] [CommRing R'] [CommRing A] [CommRing A']
  [Algebra R R'] [Algebra R A] [Algebra R A'] [Algebra R' A'] [IsScalarTower R R' A']
  {I : Ideal A} {I' : Ideal A'} {h : DividedPowers I} {k : DividedPowers I'}

theorem trace_scalar_pd {D₀ : Ideal R} {D₁ : Ideal R'}
    (g : DividedPowers D₀) (d : DividedPowers D₁)
    (gg : g.IsDPMorphism d (algebraMap R R')) (ib : I = D₀.map (algebraMap R A))
    (ph : g.IsDPMorphism h (algebraMap R A)) (pk : d.IsDPMorphism k (algebraMap R' A'))
    (F : A →ₐ[R] A') : h.IsDPMorphism k F.toRingHom := by
  apply DividedPowers.IsDPMorphism.of_comp g h k (algebraMap R A) F.toRingHom ib ph
  have eq : F.toRingHom.comp (algebraMap R A) = (algebraMap R' A').comp (algebraMap R R') :=
    RingHom.ext (fun x => (F.commutes x).trans (IsScalarTower.algebraMap_apply R R' A' x))
  rw [eq]
  exact DividedPowers.IsDPMorphism.comp _ pk gg

variable {C C' : Type u} [CommRing C] [CommRing C'] [Algebra R C] [Algebra R C']
  [Algebra R' C'] [IsScalarTower R R' C'] [Algebra C C'] [IsScalarTower R C C']
  {N N' : ℕ} {pos : 0 < N} {pos' : 0 < N'} {hN : (N : A) = 0} {hN' : (N' : A') = 0}
  {J J' : Type*} {E : PrimitiveSystem R C A J} {E' : PrimitiveSystem R' C' A' J'}

set_option maxHeartbeats 2000000 in
theorem TraceChartSystem.scalar_integral (P : TraceChartSystem E I h pos hN)
    (Q : TraceChartSystem E' I' k pos' hN')
    (W : WeierstrassCurve.Affine R) [W.IsElliptic]
    [Algebra W.CoordinateRing C] [IsScalarTower R W.CoordinateRing C]
    [IsLocalization.Away (AdjoinRoot.root W.polynomial) C]
    (F : A →ₐ[R] A') (hF : h.IsDPMorphism k F.toRingHom)
    (i j : J) (i' j' : J')
    (start : ∀ x, F (E.f i x) = E'.f i' (algebraMap C C' x))
    (finish : ∀ x, F (E.f j x) = E'.f j' (algebraMap C C' x))
    (w : Ω[C⁄R]) :
    E'.integral i' j' (KaehlerDifferential.map R R' C C' w) = F (E.integral i j w) := by
  rw [P.ei,Q.ei]
  exact trace_path_scalar_local_length_forms W C h k pos pos' hN hN' F hF
    (P.atlas.path i) (Q.atlas.path i') (P.atlas.ev i i) (P.atlas.ev i j)
    (Q.atlas.ev i' i') (Q.atlas.ev i' j') (P.atlas.zero i) (P.atlas.mem i j)
    (Q.atlas.zero i') (Q.atlas.mem i' j')
    (fun z => by rw [P.atlas.target,Q.atlas.target,← P.ef,← Q.ef,start])
    (fun z => by rw [P.atlas.target,Q.atlas.target,← P.ef,← Q.ef,finish]) w

end Q484.Crystal

