import Q484.Crystal.TraceCommonFormula
import Q484.Crystal.TraceReductionExt
import Q484.Crystal.InfPoints
import Q484.Crystal.TraceResidueClosed
import Q484.Crystal.TraceValuationModel
import Q484.Crystal.TraceSpecialFiber
import Q484.Crystal.TraceCountFixed

namespace Q484.Crystal
open WeierstrassCurve IsLocalRing PowerSeries Filter

universe u
variable {A F K : Type*} [CommRing A] [IsLocalRing A]
set_option maxHeartbeats 1800000 in
theorem slice_integral_of_formula [IsAdicComplete (maximalIdeal A) A]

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
    (P Q : Bool → MvPolynomial Bool B)
    (hgen : TraceCommonFormula B.toSubring.subtype E V q P Q)
    (hspec : TraceCommonFormula (residue B) U U β P Q) :
    ∃ (L : IntermediateField F K) (B : Subring K) (_ : IsLocalRing B),
      FiniteDimensional F L ∧ (∀ x : K, x ∈ B ↔ x ∈ L ∧ ‖x‖ ≤ 1) ∧
      ∃ g : PowerSeries A →+* B, IsLocalHom g ∧ ‖(g X : K)‖ < 1 ∧
        (∀ a : A, (g (C a) : K) = algebraMap F K (i a)) ∧
        ∃ e : VariableChange B, e • W.map g = sliceShift ((T.map PowerSeries.C).map g) l (g X) ∧
          e.map (residue B) = 1 := by


  have rat := trace_common_rational B.toSubring.subtype E V q P Q hgen
  have compat := trace_common_reduction (B := ↥B) B.toSubring.subtype (residue B) E V U
    q β P Q hgen hspec
  haveI : IsAlgClosed (ResidueField B) := trace_residue_closed B
  haveI : Infinite U.toAffine.Point := infinite_affine_points U.toAffine
  obtain ⟨red,surj,re⟩ := trace_valuation_reduction_of_model B _ E U hE hU
  have hv : U = ((W.map (PowerSeries.map (residue A))).map a).map (residue B) := by
    rw [trace_special_fiber a W T l he,hD]
    exact hU
  obtain ⟨redV,_,rv⟩ := trace_valuation_reduction_of_model B _ V U hV hv
  exact slice_integral_of_counts i hb hr W T l he ht p D hD h B a f hf fa E hE bad
    count degree genericFiber V hV U hU red redV re rv β nonScalar q rat
      (trace_reduction_ext red surj (redV.comp q) (β.comp red) (compat _ _ re rv))

end Q484.Crystal


