import Q484.Crystal.TraceIntegralQuotient
import Q484.Crystal.TraceSliceModel
import Q484.Crystal.TraceResidueSurj
import Q484.Crystal.TraceValuationRoot

namespace Q484.Crystal
open WeierstrassCurve IsLocalRing PowerSeries
variable {A F K : Type*} [CommRing A] [IsLocalRing A]
set_option maxHeartbeats 1800000 in
theorem slice_integral_of_valuation [IsAdicComplete (maximalIdeal A) A]

    [NontriviallyNormedField F] [CompleteSpace F] [NormedField K] [NormedAlgebra F K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K]
    (i : A →+* F)
    (hb : ∀ a, ‖algebraMap F K (i a)‖ ≤ 1)
    (hr : ∀ a, residue A a = 0 → ‖algebraMap F K (i a)‖ < 1)

    (W : WeierstrassCurve (PowerSeries A)) (T : WeierstrassCurve A) (l : Fin 5)
    (he : W.map (residue _) = (T.map C).map (residue _))
    (ht : ∀ w : Fin 4 → ResidueField A,
      (∀ j : Fin 5, j ≠ l → sliceTangent (T.map (residue A)) w j = 0) → w = 0)
    {L : Type*} [Field L] [Algebra (ResidueField A) L] [DecidableEq L] [IsAlgClosed L] [Infinite L]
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
    (mult : ∀ n, TraceMultiplyDegree p (inverseTwists p E n).toAffine)
    (self : ∀ n, TraceFiberLaw (inverseTwists p E n).toAffine (inverseTwists p E n).toAffine)
    (torsion : let K := (separableClosure (IntermediateField.adjoin (ResidueField A) {E.j}) L).toSubfield;
      ∀ (T : WeierstrassCurve K) [T.IsElliptic], ∀ d : ℕ, 0 < d → ¬ p ∣ d →
      ∀ Q : (T.map K.subtype).toAffine.Point, d • Q = 0 →
      ∃ P : T.toAffine.Point, traceKernelPoint T L P = Q)
    (fiber : TraceFiberLaw (inverseTwists p E 1).toAffine E.toAffine)

    [Module.Free ℤ (traceEndRing E.toAffine)]


    (V : WeierstrassCurve L) [V.IsElliptic]
    (hV : V = ((W.map (PowerSeries.map (residue A))).map a).map B.toSubring.subtype)
    (U : WeierstrassCurve (ResidueField B)) [U.IsElliptic]
    (hU : U = ((sliceShift (D.map C) l X).map a).map (residue B))
    (red : E.toAffine.Point →+ U.toAffine.Point) (redV : V.toAffine.Point →+ U.toAffine.Point)
    (re : TracePointResidue B.toSubring.subtype (residue B) E U red)
    (rv : TracePointResidue B.toSubring.subtype (residue B) V U redV)
    (β : AddMonoid.End U.toAffine.Point) (nonScalar : ∀ m : ℤ, β ≠ (m : AddMonoid.End U.toAffine.Point))
    (q : E.toAffine.Point →+ V.toAffine.Point) (rat : TraceRationalMap q)
    (compat : ∀ x, redV (q x) = β (red x)) :
    ∃ (L : IntermediateField F K) (B : Subring K) (_ : IsLocalRing B),
      FiniteDimensional F L ∧ (∀ x : K, x ∈ B ↔ x ∈ L ∧ ‖x‖ ≤ 1) ∧
      ∃ g : PowerSeries A →+* B, IsLocalHom g ∧ ‖(g X : K)‖ < 1 ∧
        (∀ a : A, (g (C a) : K) = algebraMap F K (i a)) ∧
        ∃ e : VariableChange B, e • W.map g = sliceShift ((T.map PowerSeries.C).map g) l (g X) ∧
          e.map (residue B) = 1 := by


  obtain ⟨g,hg,gx,ge⟩ := trace_slice_model D l f hf
  have start : E = (sliceLine D l).map g.toRingHom := by
    rw [hE,← ge,WeierstrassCurve.ext_iff]
    exact ⟨(fa _).symm,(fa _).symm,(fa _).symm,(fa _).symm,(fa _).symm⟩
  have surj := TracePointResidue.surjective B.toSubring.subtype (residue B) re _
    hE hU (show Function.Surjective (residue B) from residue_surjective) (trace_valuation_root B)
  refine slice_integral_of_quotient i hb hr W (T.map C) l he (slice_tangent_residue T l ht)
    p D h g hg E start bad mult self torsion fiber ?_ a B.toSubring.subtype (residue B)
    ?_ ?_ (gx.trans (fa _)) V hV U red redV re rv surj β nonScalar q rat compat
  · rw [trace_residue_constant,hD]
  · intro z hz
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply map_nonunit a
    intro hu
    have h0 := hu.map PowerSeries.constantCoeff
    rw [hz] at h0
    exact not_isUnit_zero h0
  · intro x
    rw [← fa]
    exact f.commutes x

end Q484.Crystal
