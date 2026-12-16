import Q484.Crystal.TraceMorphismFixed
import Q484.Crystal.TraceSchemePoints

open CategoryTheory AlgebraicGeometry
namespace Q484.Crystal
open WeierstrassCurve IsLocalRing PowerSeries Filter

universe u
variable {A F K : Type*} [CommRing A] [IsLocalRing A]
set_option maxHeartbeats 1800000 in
theorem slice_integral_of_scheme [IsAdicComplete (maximalIdeal A) A]

    [NontriviallyNormedField F] [CompleteSpace F] [NormedField K] [NormedAlgebra F K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K]
    (i : A →+* F)
    (hb : ∀ a, ‖algebraMap F K (i a)‖ ≤ 1)
    (hr : ∀ a, residue A a = 0 → ‖algebraMap F K (i a)‖ < 1)

    (W : WeierstrassCurve (PowerSeries A)) (T : WeierstrassCurve A) (l : Fin 5)
    (he : W.map (residue _) = (T.map C).map (residue _))
    (ht : ∀ w : Fin 4 → ResidueField A,
      (∀ j : Fin 5, j ≠ l → sliceTangent (T.map (residue A)) w j = 0) → w = 0)
    {L : Type u} [Field L] [Algebra (ResidueField A) L] [DecidableEq L] [IsAlgClosed L] [Infinite L]
    (p : ℕ) [Fact p.Prime] [CharP (ResidueField A) p] [CharP L p] [PerfectRing L p]
    (D : WeierstrassCurve (ResidueField A)) [D.IsElliptic] (hD : T.map (residue A) = D)
    (h : (sliceLine D l).c₄ ^ 3 ≠ Polynomial.C D.j * (sliceLine D l).Δ)
    (B : ValuationSubring L) [DecidableEq (ResidueField B)]

    (a : PowerSeries (ResidueField A) →+* B) [IsLocalHom a]
    (f : PowerSeries (ResidueField A) →ₐ[ResidueField A] L) (hf : Function.Injective f)
    (fa : ∀ x, f x = B.toSubring.subtype (a x))
    (E : WeierstrassCurve L) [E.IsElliptic]
    (hE : E = ((sliceShift (D.map C) l X).map a).map B.toSubring.subtype)
    (bad : ∃ B : Set L, B.Finite ∧ ∀ (W : WeierstrassCurve L) [W.IsElliptic],
      Nat.card {x : W.toAffine.Point // p • x = 0} ≠ p → W.j ∈ B)
    (count : TraceTorsionCount.{u} p)
    (degree : ∀ (S : WeierstrassCurve.Affine L) [S.IsElliptic] [DecidableEq S.FunctionField]
      (A : TraceAtlas S) (d : ℕ), 0 < d → ∀ (m : S.Point →+ S.Point), (∀ P, m P = d • P) →
      ∀ (f : S.FunctionField →ₐ[L] S.FunctionField), tracePullEval A m f →
      @Module.finrank S.FunctionField S.FunctionField _ _ f.toRingHom.toAlgebra.toModule = d^2)
    (genericFiber : TraceGenericFiber L)
    [Module.Free ℤ (traceEndRing E.toAffine)]


    (V : WeierstrassCurve L) [V.IsElliptic]
    (hV : V = ((W.map (PowerSeries.map (residue A))).map a).map B.toSubring.subtype)
    (U : WeierstrassCurve (ResidueField B)) [U.IsElliptic]
    (hU : U = ((sliceShift (D.map C) l X).map a).map (residue B))
    (β : AddMonoid.End U.toAffine.Point) (nonScalar : ∀ m : ℤ, β ≠ (m : AddMonoid.End U.toAffine.Point))
    (q : E.toAffine.Point →+ V.toAffine.Point)
    (Z : WeierstrassCurve.Affine B) (hZ : Z = ((sliceShift (D.map C) l X).map a).toAffine)
    (R : Type u) [CommRing R] [Algebra B R] [Algebra Z.CoordinateRing R]
    [IsScalarTower B Z.CoordinateRing R] (d : Z.CoordinateRing) [IsLocalization.Away d R]
    (N : WeierstrassCurve.Affine B) (hN : N = ((W.map (PowerSeries.map (residue A))).map a).toAffine)
    (π : Spec (.of R) ⟶ Spec (.of N.CoordinateRing))
    (hπ : π ≫ Spec.map (CommRingCat.ofHom (algebraMap B N.CoordinateRing)) =
      Spec.map (CommRingCat.ofHom (algebraMap B R)))
    (point : R →+* ResidueField B)
    (hpoint : ∀ z, point (algebraMap B R z) = residue B z)
    (gen : TraceSchemePoints (B := ↥B) B.toSubring.subtype Z N π E V
      (by rw [hZ]; exact hE) (by rw [hN]; exact hV) q)
    (spec : TraceSchemePoints (residue B) Z N π U U
      (by rw [hZ]; exact hU)
      (by rw [hN]; change U = ((W.map (PowerSeries.map (residue A))).map a).map (residue B)
          rw [trace_special_fiber a W T l he,hD]; exact hU) β) :
    ∃ (L : IntermediateField F K) (B : Subring K) (_ : IsLocalRing B),
      FiniteDimensional F L ∧ (∀ x : K, x ∈ B ↔ x ∈ L ∧ ‖x‖ ≤ 1) ∧
      ∃ g : PowerSeries A →+* B, IsLocalHom g ∧ ‖(g X : K)‖ < 1 ∧
        (∀ a : A, (g (C a) : K) = algebraMap F K (i a)) ∧
        ∃ e : VariableChange B, e • W.map g = sliceShift ((T.map PowerSeries.C).map g) l (g X) ∧
          e.map (residue B) = 1 := by


  exact slice_integral_of_morphism i hb hr W T l he ht p D hD h B a f hf fa E hE bad count
    degree genericFiber V hV U hU β nonScalar q Z hZ R d N hN
    (traceSchemePull π hπ) point hpoint
    (trace_morphism_points_of_scheme _ _ _ π hπ _ _ _ _ _ gen)
    (trace_morphism_points_of_scheme _ _ _ π hπ _ _ _ _ _ spec)

end Q484.Crystal
