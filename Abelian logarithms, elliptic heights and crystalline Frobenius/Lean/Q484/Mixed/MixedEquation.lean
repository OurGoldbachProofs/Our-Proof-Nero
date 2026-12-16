import Q484.Mixed.MixedConclusion
import Q484.Spread.Conclusion
import Q484.Readout.ComplexLift
import Q484.Readout.OrbitTower

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Spread
open scoped CategoryTheory.MonObj Classical
namespace Q484.Mixed
open Q484.Readout MvPolynomial
set_option maxHeartbeats 1600000

/-- A failed geometric assertion produces one rational relation with
positive arity. Its field of definition carries the marked point,
the coordinate system and both scalar towers. -/
theorem mixed_equation_of_failure (failure : ¬ allPlacesMixedLogarithm) :
    ∃ (Ω : Type) (_ : Field Ω) (_ : CharZero Ω) (_ : IsAlgClosed Ω)
      (_ : Algebra.IsAlgebraic ℚ Ω) (p : ℕ) (_ : Fact p.Prime)
      (L : Type) (_ : NontriviallyNormedField L) (_ : CharZero L)
      (_ : NormedAlgebra ℚ_[p] L) (_ : CompleteSpace L) (_ : IsAlgClosed L)
      (_ : Algebra Ω L) (K : Type) (_ : Field K) (_ : NumberField K)
      (_ : Algebra K Ω) (_ : IsAlgClosure K Ω) (_ : Algebra K L)
      (_ : IsScalarTower K Ω L) (_ : Algebra K ℂ) (_ : Algebra Ω ℂ)
      (_ : IsScalarTower K Ω ℂ) (A : AbelianVariety K) (E : VectorExtension A)
      (n : ℕ) (T : Type) (_ : Fintype T) (_ : Nonempty (Fin n ⊕ T)) (c : E.parameters (Fin n))
      (l : E.points →+ (Fin n → L)) (R : E.points) (u : Kˣ) (a : T → Kˣ)
      (g : Kˣ →* Multiplicative L) (f : MvPolynomial (Fin n ⊕ T) ℚ),
      Dense {z : L | IsAlgebraic ℚ_[p] z} ∧ (∃ i : K, i^2 = -1) ∧
      E.universal ∧ (baseChangeExtension Ω E).universal ∧ E.goodParameters c ∧
      (baseChangeExtension Ω E).goodParameters (changeChart Ω c) ∧
      E.normalizedLog p c l ∧
      DenseRange (fun m : ℤ => pointSupport A.variety (m • E.project (fieldSource K) R).toMul) ∧
      (u : K) = p ∧ independentModP u a ∧ NormalizedLog p (algebraMap K L) g ∧
      f ≠ 0 ∧ aeval (Sum.elim (l R) (fun i => (g (a i)).toAdd)) f = 0 := by
  by_contra no
  apply failure
  apply mixedLogarithm_of_number_field
  intro Ω _ _ _ _ p _ L _ _ _ _ _ _ dense K _ _ _ _ _ _ hi A E hu hu' n c hc hc' l hl R hd
    T _ u hu₀ a ha g hg f hf hzero
  cases isEmpty_or_nonempty (Fin n ⊕ T) with
  | inl h =>
    have hfree : AlgebraicIndependent ℚ (Sum.elim (l R) (fun i => (g (a i)).toAdd)) := algebraicIndependent_empty_type
    exact hf (algebraicIndependent_iff.mp hfree f hzero)
  | inr h =>
    let σ : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
    obtain ⟨τ,he⟩ := complexLift Ω σ
    letI := σ.toRingHom.toAlgebra
    letI := τ.toRingHom.toAlgebra
    letI : IsScalarTower K Ω ℂ := lift_tower σ τ he
    exact no ⟨Ω, inferInstance, inferInstance, inferInstance, inferInstance, p, inferInstance,
      L, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      K, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, A, E, n, T, inferInstance, h, c, l, R, u, a, g, f, dense, hi,
      hu, hu', hc, hc', hl, hd, hu₀, ha, hg, hf, hzero⟩

end Q484.Mixed

