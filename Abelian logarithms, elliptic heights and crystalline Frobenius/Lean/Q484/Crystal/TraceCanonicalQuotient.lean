import Q484.Crystal.TraceCanonicalAction
import Q484.Crystal.TraceCurveAddition
import Q484.Crystal.TraceQuotientFixed
open CategoryTheory.Limits
open CategoryTheory AlgebraicGeometry
namespace Q484.Crystal
open WeierstrassCurve IsLocalRing PowerSeries Filter

universe u
variable {A F K : Type*} [CommRing A] [IsLocalRing A]
set_option maxHeartbeats 5000000 in
theorem slice_integral_of_group_quotient [IsAdicComplete (maximalIdeal A) A]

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

    (Z : WeierstrassCurve.Affine B) (hZ : Z = ((sliceShift (D.map C) l X).map a).toAffine)
    (N : WeierstrassCurve.Affine B) (hN : N = ((W.map (PowerSeries.map (residue A))).map a).toAffine)
    {S Y : Scheme.{u}} (j : Spec (.of Z.CoordinateRing) ⟶ S)
    (k : Spec (.of N.CoordinateRing) ⟶ Y) [IsOpenImmersion j] [IsOpenImmersion k]
    (m : S ⟶ Y) (b : Y ⟶ Spec (.of ↥B))
    (hj : j ≫ m ≫ b = Spec.map (CommRingCat.ofHom (algebraMap B Z.CoordinateRing)))
    (hk : k ≫ b = Spec.map (CommRingCat.ofHom (algebraMap B N.CoordinateRing)))
    (o : Spec (.of ↥B) ⟶ S) (o' : Spec (.of ↥B) ⟶ Y)
    (ho : Disjoint (Set.range o) (Set.range j))
    (ho' : Disjoint (Set.range o') (Set.range k))
    [IsClosedImmersion o'] (cover : Set.range o' ∪ Set.range k = Set.univ)
    (sectionO : o' ≫ b = 𝟙 _) (zero : o ≫ m = o')
    (μ : pullback (m ≫ b) (m ≫ b) ⟶ S) (ν : pullback b b ⟶ Y)
    (square : μ ≫ m = traceCurveSquare (m ≫ b) b m rfl ≫ ν)
    (source : ∀ P Q,
      (traceCanonicalChart B.toSubring.subtype Z j E (by rw [hZ]; exact hE) o ho).point (P+Q) =
        traceCurveAddition (m ≫ b) μ
          ((traceCanonicalChart B.toSubring.subtype Z j E (by rw [hZ]; exact hE) o ho).point P)
          ((traceCanonicalChart B.toSubring.subtype Z j E (by rw [hZ]; exact hE) o ho).point Q))
    (target : ∀ P Q,
      (traceCanonicalChart B.toSubring.subtype N k V (by rw [hN]; exact hV) o' ho').point (P+Q) =
        traceCurveAddition b ν
          ((traceCanonicalChart B.toSubring.subtype N k V (by rw [hN]; exact hV) o' ho').point P)
          ((traceCanonicalChart B.toSubring.subtype N k V (by rw [hN]; exact hV) o' ho').point Q))
    (spec : ∀ P, (traceCanonicalChart (residue B) Z j U
      (by rw [hZ]; exact hU) o ho).point P ≫ m =
      (traceCanonicalChart (residue B) N k U (by
        rw [hN]
        change U = ((W.map (PowerSeries.map (residue A))).map a).map (residue B)
        rw [trace_special_fiber a W T l he,hD]
        exact hU) o' ho').point (β P)) :
    ∃ (L : IntermediateField F K) (B : Subring K) (_ : IsLocalRing B),
      FiniteDimensional F L ∧ (∀ x : K, x ∈ B ↔ x ∈ L ∧ ‖x‖ ≤ 1) ∧
      ∃ g : PowerSeries A →+* B, IsLocalHom g ∧ ‖(g X : K)‖ < 1 ∧
        (∀ a : A, (g (C a) : K) = algebraMap F K (i a)) ∧
        ∃ e : VariableChange B, e • W.map g = sliceShift ((T.map PowerSeries.C).map g) l (g X) ∧
          e.map (residue B) = 1 := by


  obtain ⟨q,gen,_⟩ := trace_canonical_action B.toSubring.subtype Z N j k E V
    (by rw [hZ]; exact hE) (by rw [hN]; exact hV) o o' ho ho' cover m b sectionO zero hj hk
    (traceCurveAddition (m ≫ b) μ) (traceCurveAddition b ν) source target
    (trace_curve_addition_hom b m μ ν square (Spec.map (CommRingCat.ofHom B.toSubring.subtype)))
  exact slice_integral_of_relative_quotient i hb hr W T l he ht p D hD h B a f hf fa E hE
    bad count degree genericFiber V hV U hU β nonScalar q Z hZ N hN j k m b hj hk
    o o' ho ho' gen spec

end Q484.Crystal
