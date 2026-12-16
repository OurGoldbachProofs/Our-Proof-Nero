import Q484.Main.NumberFieldMultiples
import Q484.Readout.ComplexLift
import Q484.Readout.OrbitTower

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Spread
open scoped CategoryTheory.MonObj Classical
namespace Q484.Main
open Q484.Readout MvPolynomial
set_option maxHeartbeats 1600000

/-- A failed geometric assertion produces one rational relation with
positive arity. Its field of definition carries the marked point,
the coordinate system and both scalar towers. -/
theorem multiple_equation_of_failure (failure : ¬ allPlacesUniversalLogarithm) :
    ∃ (Ω : Type) (_ : Field Ω) (_ : CharZero Ω) (_ : IsAlgClosed Ω)
      (_ : Algebra.IsAlgebraic ℚ Ω) (p : ℕ) (_ : Fact p.Prime)
      (L : Type) (_ : NontriviallyNormedField L) (_ : CharZero L)
      (_ : NormedAlgebra ℚ_[p] L) (_ : CompleteSpace L) (_ : IsAlgClosed L)
      (_ : Algebra Ω L) (K : Type) (_ : Field K) (_ : NumberField K)
      (_ : Algebra K Ω) (_ : IsAlgClosure K Ω) (_ : Algebra K L)
      (_ : IsScalarTower K Ω L) (_ : Algebra K ℂ) (_ : Algebra Ω ℂ)
      (_ : IsScalarTower K Ω ℂ) (A : AbelianVariety K) (E : VectorExtension A)
      (n : ℕ) (_ : Nonempty (Fin n)) (c : E.parameters (Fin n))
      (l : E.points →+ (Fin n → L)) (R : E.points) (f : MvPolynomial (Fin n) ℚ),
      Dense {z : L | IsAlgebraic ℚ_[p] z} ∧ (∃ i : K, i^2 = -1) ∧
      E.universal ∧ (baseChangeExtension Ω E).universal ∧ E.goodParameters c ∧
      (baseChangeExtension Ω E).goodParameters (changeChart Ω c) ∧
      E.normalizedLog p c l ∧
      (∀ a : ℕ, 0 < a → DenseRange (fun m : ℤ => pointSupport A.variety
        (m • E.project (fieldSource K) (a • R)).toMul)) ∧
      f ≠ 0 ∧ aeval (l R) f = 0 := by
  by_contra no
  apply failure
  intro Ω _ _ _ _ p _ L _ _ _ _ _ _ dense B V hv
  refine ⟨V.project_surjective (L := Ω) (𝟙 (Spec (.of Ω))), ?_⟩
  intro n C hg
  obtain ⟨log,hlog,_⟩ := V.exists_unique_normalizedLog (L := L) p C hg
  refine ⟨log,hlog,fun x hx => ?_⟩
  obtain ⟨K,_,_,_,_,_,_,A,E,c,l,R,hi,hu,hu',hc,hc',hl,hd,eq⟩ :=
    number_field_multiples hv C hg log hlog x hx
  rw [← eq]
  suffices h : AlgebraicIndependent ℚ (l R) from h.extendScalars Ω
  apply algebraicIndependent_iff.mpr
  intro f hzero
  by_contra hf
  cases isEmpty_or_nonempty (Fin n) with
  | inl h =>
    have hfree : AlgebraicIndependent ℚ (l R) := algebraicIndependent_empty_type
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
      inferInstance, inferInstance, inferInstance, A, E, n, h, c, l, R, f, dense, hi,
      hu, hu', hc, hc', hl, hd, hf, hzero⟩

end Q484.Main
