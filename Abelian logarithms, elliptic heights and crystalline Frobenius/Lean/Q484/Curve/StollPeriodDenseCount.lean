import Q484.Curve.StollAllPlacesDenseCount
import Q484.Curve.StollHomFinite
import Q484.Curve.SigmaSplitActual
import Q484.Curve.StollRRSections
namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank TopologicalSpace Module MvPolynomial
open scoped CategoryTheory.MonObj
attribute [local instance] schemePointZariski pointZariski Lie.localAlgebra

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
variable (C : Over (Spec (.of k))) [IsProper C.hom] [IsIntegral C.left]
local notation "Pts" => (fieldSource k ⟶ C)

set_option maxHeartbeats 4300000 in
theorem stoll_period_dense_count (main : allPlacesAbelianLogarithm)
    {c : ℕ → ℕ → ℝ} (ggk : GGKUniform stollVeryAmple c)
    {K : Type} {n : ℕ} [NontriviallyNormedField K] [CharZero K] [CompleteSpace K] [Algebra k K] [IsAlgClosed K]
    [Algebra.IsAlgebraic ℚ k] [Algebra k ℂ] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]

    (A : AbelianVariety k) (f : C ⟶ A.variety)
    (hxC : topologicalKrullDim C.left ≤ 1)
    (gen : ∀ (Z : Over (Spec (.of k))) [GrpObj Z] [IsCommMonObj Z]
      (i : Z ⟶ A.variety) [IsMonHom i] [IsClosedImmersion i.left],
      (∀ x y, ∃ z : fieldSource k ⟶ Z, z ≫ i =
        (stollCurvePoints C A f x - stollCurvePoints C A f y).toMul) → Surjective i.left)
    (hd : Dense {z : K | IsAlgebraic ℚ_[p] z})
    (Γ : AddSubgroup A.points) (L : A.points →+ ((Fin n) → K))

    (chart : A.parameters (Fin n)) (good : A.goodParameters chart) (hn : A.normalizedLog p chart L)

    [Algebra k C.left.functionField]
    [∀ x : Pts, IsDiscreteValuationRing (stollStalk C x)]

    [∀ x : Pts, IsScalarTower k (stollStalk C x) C.left.functionField]
    (uniformizer : ∀ x : Pts, stollStalk C x) (irr : ∀ x, Irreducible (uniformizer x))

    (rr : ∃ g : ℤ, ∀ D, stollDegree D + 1 - g ≤ (finrank k (stollSections C uniformizer irr D) : ℤ))
    (complement : ∀ (P X : AbelianVariety k) (i : X.variety ⟶ P.variety) [IsMonHom i],
      IsClosedImmersion i.left → ∃ (Z : AbelianVariety k) (j : X.variety ⟶ Z.variety)
        (r : Z.variety ⟶ X.variety) (q : Z.variety ⟶ P.variety),
          IsMonHom r ∧ IsMonHom q ∧ j ≫ r = 𝟙 _ ∧ j ≫ q = i ∧ Etale q.left)
    (period : ∀ P : AbelianVariety k, ∃ (d : ℕ) (b : Basis (Fin d) k
      (lieSpace P.variety P.origin)), Nonempty (SigmaExponential P b))
    (fg : ∃ S : Finset A.points, AddSubgroup.closure (S : Set A.points) = Γ)
    (dense : Dense (Γ : Set A.points))
    (proper : finrank K (Submodule.span K (L '' (Γ : Set A.points))) < n)
    (projective : ∀ Y : AbelianVariety k, ∃ (J : Type) (_ : Fintype J) (v : Y.points → J → k),
      stollProjectiveEmbedding Y v) :
    (∀ (q : ℕ) [Fact q.Prime] (T : Type) [NontriviallyNormedField T] [CharZero T]
      [CompleteSpace T] [IsAlgClosed T] [Algebra k T] [NormedAlgebra ℚ_[q] T],
      Dense {z : T | IsAlgebraic ℚ_[q] z} →
      ∀ N : A.points →+ (Fin n → T), A.normalizedLog q chart N →
        commonZeros Γ (stollCurvePoints C A f) L K = commonZeros Γ (stollCurvePoints C A f) N T) ∧
    ∃ (r : ℕ) (g : Fin r → A.points) (F : FamilyGeometry A g),
      Set.range g ⊆ Γ ∧ LinearIndependent K (L ∘ g) ∧
    ∃ (H : StollSubgroups A → AbelianVariety k)
      (inc : ∀ i, (H i).variety ⟶ A.variety) (mon : ∀ i, IsMonHom (inc i)),
    letI := mon
    (∀ i, IsClosedImmersion (inc i).left) ∧ (∀ i, subgroupPoints (H i) A (inc i) = i.val) ∧
    ∃ j : StollSubgroups A,
    (∀ v ∈ subgroupLie (H j) A (inc j) chart, algebraMap k K ∘ v ∈ Submodule.span K (L '' (Γ : Set A.points))) ∧
    (∀ i, (∀ v ∈ subgroupLie (H i) A (inc i) chart, algebraMap k K ∘ v ∈ Submodule.span K (L '' (Γ : Set A.points))) →
      subgroupPoints (H i) A (inc i) ≤ subgroupPoints (H j) A (inc j)) ∧
    (subgroupPoints (H j) A (inc j) : Set A.points) ⊆ logPreimage Γ L K ∧
    ∃ (Y : AbelianVariety k) (π : A.variety ⟶ Y.variety) (mon : IsMonHom π),
      letI := mon
      LocallyOfFiniteType π.left ∧ Surjective π.left ∧
      subgroupPoints (H j) A (inc j) ≤ (mapPoints A Y π).ker ∧
      LinearMap.ker (factorDifferential Y A π) = LinearMap.range (factorDifferential A (H j) (inc j)) ∧
      1 < topologicalKrullDim Y.variety.left ∧
      ∃ (J : Type) (_ : Fintype J) (v : Y.points → J → k),
        stollProjectiveEmbedding Y v ∧

    ∃ w : J → C.left.functionField, ∃ R : Pts →₀ ℤ, (∀ x, ∃ i, v (mapPoints A Y π (stollCurvePoints C A f x)) i ≠ 0 ∧
      ∃ h : w i ≠ 0, R x = stollPrincipal C hxC uniformizer irr (Units.mk0 (w i) h)⁻¹ x) ∧
    stollLinearDegree v (Set.range (mapPoints A Y π ∘ stollCurvePoints C A f)) ≤ (stollDegree R).toNat ∧
    (commonZeros Γ (stollCurvePoints C A f) L K).Finite ∧
    ((commonZeros Γ (stollCurvePoints C A f) L K).ncard : ℝ) ≤
      (stollDegree R).toNat *
      (max 1 (c (n - finrank k (subgroupLie (H j) A (inc j) chart))
        (stollLinearDegree v (Set.range (mapPoints A Y π ∘ stollCurvePoints C A f))))) ^ (1 + finrank ℚ (stollHomSpace F.B Y)) := by
  have polar := sigmaComplementPolar complement
  obtain ⟨emptySection,existsSection⟩ := stollRRSections C hxC uniformizer irr rr
  exact stoll_all_places_dense_count C main ggk p A f hxC gen hd Γ L chart good hn
    uniformizer irr emptySection existsSection (fun H i _ h => polar A H i h)
    fg dense proper projective (stollHomFinite K p period)
    (sigma_split_actual K p sigmaMilneFiniteFlat polar)

end Q484.Curve
