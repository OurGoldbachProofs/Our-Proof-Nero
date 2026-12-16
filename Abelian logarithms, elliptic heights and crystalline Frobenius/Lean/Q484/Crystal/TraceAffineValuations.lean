import Q484.Crystal.TraceLocalValuation
import Q484.Crystal.TraceLocalDenominator

namespace Q484.Crystal

theorem trace_affine_valuations {L U P : Type*} [Field L] [Field U] [Algebra L U]
    (F : P → U →ₐ[L] LaurentSeries L) (R : Subalgebra L U)
    (localRing : ∀ (m : Ideal R) [m.IsPrime], m.IsMaximal →
      ∃ V : ValuationSubring U, ∃ _ : Algebra R V, IsScalarTower R V U ∧
        IsLocalization.AtPrime V m)
    (point : ∀ m : Ideal R, m.IsMaximal → ∃ q : P,
      (∀ a : R, a ∈ m ↔ (F q (a : U)).coeff 0 = 0) ∧
      (∀ a : R, 0 ≤ (F q (a : U)).order)) :
    traceAffineValuations F R := by
  intro m hm
  haveI : m.IsPrime := hm.isPrime
  obtain ⟨V,hV,ht,hl⟩ := localRing m hm
  obtain ⟨q,hr,ho⟩ := point m hm
  exact ⟨q,hr,ho,trace_local_valuation R m V⟩

end Q484.Crystal
