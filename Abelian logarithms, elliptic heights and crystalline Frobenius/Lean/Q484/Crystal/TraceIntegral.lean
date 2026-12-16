import Q484.Crystal.TraceEndRing
import Q484.Crystal.SliceIntegral

namespace Q484.Crystal
open WeierstrassCurve IsLocalRing PowerSeries

theorem trace_scalar_specialization {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (red : G →+ H) (surj : Function.Surjective red)
    (φ : AddMonoid.End G) (β : AddMonoid.End H)
    (eq : ∀ x, red (φ x) = β (red x)) (m : ℤ) (hm : φ = (m : AddMonoid.End G)) :
    β = (m : AddMonoid.End H) := by
  apply AddMonoidHom.ext
  intro y
  obtain ⟨x,rfl⟩ := surj y
  subst φ
  refine (eq x).symm.trans ?_
  change red ((m : AddMonoid.End G) x) = (m : AddMonoid.End H) (red x)
  rw [← zsmul_one m, ← zsmul_one m]
  change red (m • x) = m • red x
  exact map_zsmul red m x

variable {A F K : Type*} [CommRing A] [IsLocalRing A]
set_option maxHeartbeats 1800000 in
theorem slice_integral_of_rational_action [IsAdicComplete (maximalIdeal A) A]

    [NontriviallyNormedField F] [CompleteSpace F] [NormedField K] [NormedAlgebra F K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K]
    (i : A →+* F)
    (hb : ∀ a, ‖algebraMap F K (i a)‖ ≤ 1)
    (hr : ∀ a, residue A a = 0 → ‖algebraMap F K (i a)‖ < 1)
    (W T : WeierstrassCurve (PowerSeries A)) (l : Fin 5)
    (he : W.map (residue _) = T.map (residue _))
    (ht : ∀ w : Fin 4 → ResidueField (PowerSeries A),
      (∀ j : Fin 5, j ≠ l → sliceTangent (T.map (residue _)) w j = 0) → w = 0)

    {k L : Type*} [Field k] [Field L] [Algebra k L] [DecidableEq L] [IsAlgClosed L] [Infinite L]
    (p : ℕ) [Fact p.Prime] [CharP k p] [CharP L p] [PerfectRing L p]
    (D : WeierstrassCurve k) [D.IsElliptic]
    (h : (sliceLine D l).c₄ ^ 3 ≠ Polynomial.C D.j * (sliceLine D l).Δ)
    (g : (Polynomial k) →ₐ[k] L) (hg : Function.Injective g)
    (E : WeierstrassCurve L) [E.IsElliptic] (start : E = (sliceLine D l).map g.toRingHom)
    (bad : ∃ B : Set L, B.Finite ∧ ∀ (W : WeierstrassCurve L) [W.IsElliptic],
      Nat.card {x : W.toAffine.Point // p • x = 0} ≠ p → W.j ∈ B)
    (mult : ∀ n, TraceMultiplyDegree p (inverseTwists p E n).toAffine)
    (self : ∀ n, TraceFiberLaw (inverseTwists p E n).toAffine (inverseTwists p E n).toAffine)
    (torsion : let K := (separableClosure (IntermediateField.adjoin k {E.j}) L).toSubfield;
      ∀ (T : WeierstrassCurve K) [T.IsElliptic], ∀ d : ℕ, 0 < d → ¬ p ∣ d →
      ∀ Q : (T.map K.subtype).toAffine.Point, d • Q = 0 →
      ∃ P : T.toAffine.Point, traceKernelPoint T L P = Q)
    (fiber : TraceFiberLaw (inverseTwists p E 1).toAffine E.toAffine)

    [Module.Free ℤ (traceEndRing E.toAffine)]

    {H : Type*} [AddCommGroup H]
    (red : E.toAffine.Point →+ H) (surj : Function.Surjective red)
    (β : AddMonoid.End H) (nonScalar : ∀ m : ℤ, β ≠ (m : AddMonoid.End H))
    (quotientAction : ∀ v : Fin 5 → PowerSeries (ResidueField A), (∀ j, constantCoeff (v j) = 0) →
      ∀ hu : IsUnit (1 + v 0), sliceChange v hu • W.map (PowerSeries.map (residue A)) =
        sliceShift (T.map (PowerSeries.map (residue A))) l X →
      ∃ φ : AddMonoid.End E.toAffine.Point, TraceRationalMap φ ∧ ∀ x, red (φ x) = β (red x)) :
    ∃ (L : IntermediateField F K) (B : Subring K) (_ : IsLocalRing B),
      FiniteDimensional F L ∧ (∀ x : K, x ∈ B ↔ x ∈ L ∧ ‖x‖ ≤ 1) ∧
      ∃ g : PowerSeries A →+* B, IsLocalHom g ∧ ‖(g X : K)‖ < 1 ∧
        (∀ a : A, (g (C a) : K) = algebraMap F K (i a)) ∧
        ∃ e : VariableChange B, e • W.map g = sliceShift (T.map g) l (g X) ∧
          e.map (residue B) = 1 := by

  refine slice_integral_obstruction i hb hr W T l he ht ?_
  intro v hv hu heq
  obtain ⟨φ,hφ,compat⟩ := quotientAction v hv hu heq
  obtain ⟨m,hm⟩ := slice_rational_scalar p D l h g hg E start bad mult self torsion fiber φ hφ
  exact nonScalar m (trace_scalar_specialization red surj φ β compat m hm)

end Q484.Crystal
