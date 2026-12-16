import Q484.Curve.QuotientGenerators
namespace Q484.Curve
open Q484.Local Q484.Spread CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank MvPolynomial Module
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
noncomputable section

variable {K : Type} [Field K] [IsAlgClosed K]

variable [CharZero K] [Algebra.IsAlgebraic ℚ K]
    {L : Type} [NontriviallyNormedField L] [CharZero L] [CompleteSpace L] [Algebra K L]
    {a d b : ℕ} {J : Type} [Fintype J]

set_option maxHeartbeats 1000000 in
theorem quotient_projected_test (H A B Q : AbelianVariety K)
    (q : A.variety ⟶ Q.variety) [IsMonHom q] [LocallyOfFiniteType q.left] [Surjective q.left]
    (i : H.variety ⟶ A.variety) [IsMonHom i] [Mono i.left]
    (pb : IsPullback i.left H.variety.hom q.left Q.origin.left)
    (f : B.variety ⟶ Q.variety) [IsMonHom f]
    (C : A.parameters (Fin a)) (hc : A.goodParameters C)
    (D : B.parameters (Fin d)) (hd : B.goodParameters D)
    (E : Q.parameters (Fin b)) (he : Q.goodParameters E)
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (logA : A.points →+ (Fin a → L)) (ha : A.normalizedLog p C logA)
    (logB : B.points →+ (Fin d → L)) (hb : B.normalizedLog p D logB)
    (logQ : Q.points →+ (Fin b → L)) (hq : Q.normalizedLog p E logQ)
    (Γ : AddSubgroup A.points) (P : B.points) (hx : AlgebraicIndependent K (logB P))
    (π : J → (B.variety ⟶ Q.variety)) [∀ j, IsMonHom (π j)]
    (g : J → A.points) (gen : Γ = AddSubgroup.closure (Set.range g))
    (n : ℕ) (hn : 0 < n) (proj : ∀ j, mapPoints B Q (π j) P = n • mapPoints A Q q (g j))
    (sub : ∀ w : lieSpace H.variety H.origin,
      algebraMap K L ∘ chartDerivative (C.pull i (MonObj.one_comp (X := fieldSource K) i)) w ∈
        Submodule.span L (logA '' (Γ : Set A.points))) :
    let M := Matrix.of fun (k : Fin b) (j : J) => MvPolynomial.C (n : K)⁻¹ *
      ∑ l : Fin d, MvPolynomial.C ((B.trivialExtension.coordinateMatrix D
        (B.trivial_goodParameters D hd) (E.pull (π j) (MonObj.one_comp (X := fieldSource K) (π j)))) k l) * MvPolynomial.X l
    let df := B.trivialExtension.coordinateMatrix D (B.trivial_goodParameters D hd)
      (E.pull f (MonObj.one_comp (X := fieldSource K) f))
    (rationalTensor Q.points (mapPoints B Q f P) ∈ Submodule.span ℚ
      (rationalTensor Q.points '' (mapPoints A Q q '' logPreimage Γ logA L)) ↔
      ∀ y : Fin d → K, finrank K (columnsAt M y) = finrank L (columnsAt M (logB P)) →
        Matrix.toLin' df y ∈ columnsAt M y) := by
  intro M df
  refine quotient_generators_test H A B Q q i pb f C hc D hd E he p logA ha logB hb
    logQ hq Γ P hx M g gen ?_ sub
  intro j k
  have h := B.normalizedLog_natural Q (π j) D hd E he p logB hb logQ hq P
  change logQ (mapPoints B Q (π j) P) = _ at h
  rw [proj,map_nsmul] at h
  have hval := congrFun h k
  rw [Pi.smul_apply,nsmul_eq_mul] at hval
  have hn' : (n : L) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [M,Matrix.of_apply,map_mul,map_inv₀,aeval_C,map_natCast,map_sum,aeval_X]
  apply mul_left_cancel₀ hn'
  rw [← mul_assoc,mul_inv_cancel₀ hn',one_mul]
  exact hval

end
end Q484.Curve


