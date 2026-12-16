import Q484.Crystal.TraceIntegral
import Q484.Crystal.TraceQuotientAction

namespace Q484.Crystal
open WeierstrassCurve IsLocalRing PowerSeries
variable {A F K : Type*} [CommRing A] [IsLocalRing A]
set_option maxHeartbeats 1800000 in
theorem slice_integral_of_quotient [IsAdicComplete (maximalIdeal A) A]

    [NontriviallyNormedField F] [CompleteSpace F] [NormedField K] [NormedAlgebra F K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K]
    (i : A →+* F)
    (hb : ∀ a, ‖algebraMap F K (i a)‖ ≤ 1)
    (hr : ∀ a, residue A a = 0 → ‖algebraMap F K (i a)‖ < 1)
    (W T : WeierstrassCurve (PowerSeries A)) (l : Fin 5)
    (he : W.map (residue _) = T.map (residue _))
    (ht : ∀ w : Fin 4 → ResidueField (PowerSeries A),
      (∀ j : Fin 5, j ≠ l → sliceTangent (T.map (residue _)) w j = 0) → w = 0)

    {L : Type*} [Field L] [Algebra (ResidueField A) L] [DecidableEq L] [IsAlgClosed L] [Infinite L]
    (p : ℕ) [Fact p.Prime] [CharP (ResidueField A) p] [CharP L p] [PerfectRing L p]
    (D : WeierstrassCurve (ResidueField A)) [D.IsElliptic]
    (h : (sliceLine D l).c₄ ^ 3 ≠ Polynomial.C D.j * (sliceLine D l).Δ)
    (g : (Polynomial (ResidueField A)) →ₐ[(ResidueField A)] L) (hg : Function.Injective g)
    (E : WeierstrassCurve L) [E.IsElliptic] (start : E = (sliceLine D l).map g.toRingHom)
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

    (constant : T.map (PowerSeries.map (residue A)) = D.map PowerSeries.C)
    {B R : Type*} [CommRing B] [Field R] [DecidableEq R]
    (a : PowerSeries (ResidueField A) →+* B) (j : B →+* L) (r : B →+* R)
    (origin : ∀ z, constantCoeff z = 0 → r (a z) = 0)
    (ac : ∀ x : ResidueField A, j (a (PowerSeries.C x)) = algebraMap (ResidueField A) L x)
    (gx : g Polynomial.X = j (a PowerSeries.X))
    (V : WeierstrassCurve L) [V.IsElliptic]
    (hV : V = ((W.map (PowerSeries.map (residue A))).map a).map j)
    (U : WeierstrassCurve R) [U.IsElliptic]
    (red : E.toAffine.Point →+ U.toAffine.Point) (redV : V.toAffine.Point →+ U.toAffine.Point)
    (re : TracePointResidue j r E U red) (rv : TracePointResidue j r V U redV)
    (surj : Function.Surjective red)
    (β : AddMonoid.End U.toAffine.Point) (nonScalar : ∀ m : ℤ, β ≠ (m : AddMonoid.End U.toAffine.Point))
    (q : E.toAffine.Point →+ V.toAffine.Point) (rat : TraceRationalMap q)
    (compat : ∀ x, redV (q x) = β (red x)) :
    ∃ (L : IntermediateField F K) (B : Subring K) (_ : IsLocalRing B),
      FiniteDimensional F L ∧ (∀ x : K, x ∈ B ↔ x ∈ L ∧ ‖x‖ ≤ 1) ∧
      ∃ g : PowerSeries A →+* B, IsLocalHom g ∧ ‖(g X : K)‖ < 1 ∧
        (∀ a : A, (g (C a) : K) = algebraMap F K (i a)) ∧
        ∃ e : VariableChange B, e • W.map g = sliceShift (T.map g) l (g X) ∧
          e.map (residue B) = 1 := by

  refine slice_integral_of_rational_action i hb hr W T l he ht p D h g hg E start bad mult
    self torsion fiber red surj β nonScalar ?_
  intro v hv hu e
  rw [constant] at e
  exact trace_quotient_action a j r origin ac g gx (W.map (PowerSeries.map (residue A)))
    D l E V start hV U red redV re rv β q rat compat v hv hu e

end Q484.Crystal
