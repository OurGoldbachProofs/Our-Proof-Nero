import Q484.Curve.StollDenseActual
import Q484.Curve.StollLiftActual
namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank TopologicalSpace Module MvPolynomial
open scoped CategoryTheory.MonObj
attribute [local instance] schemePointZariski pointZariski Lie.localAlgebra

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
variable (C : Over (Spec (.of k))) [IsProper C.hom] [IsIntegral C.left]
local notation "Pts" => (fieldSource k ⟶ C)

set_option maxHeartbeats 4300000 in
theorem stoll_all_places_dense_count (main : allPlacesAbelianLogarithm)
    {c : ℕ → ℕ → ℝ} (ggk : GGKUniform stollVeryAmple c)
    {K : Type} {n : ℕ} [NontriviallyNormedField K] [CharZero K] [CompleteSpace K] [Algebra k K] [IsAlgClosed K]
    [Algebra.IsAlgebraic ℚ k] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    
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

    (emptySection : ∃ D, stollSections C uniformizer irr D = ⊥)
    (existsSection : ∃ bound : ℤ, ∀ D, bound ≤ stollDegree D → stollSections C uniformizer irr D ≠ ⊥)
    (polar : ∀ (H : AbelianVariety k) (i : H.variety ⟶ A.variety) [IsMonHom i] [IsClosedImmersion i.left],
      ∃ (D : AbelianVariety k) (φ : A.variety ⟶ D.variety),
        IsMonHom φ ∧ IsFinite (i ≫ φ).left ∧ Surjective (i ≫ φ).left ∧ Etale (i ≫ φ).left)
    (fg : ∃ S : Finset A.points, AddSubgroup.closure (S : Set A.points) = Γ)
    (dense : Dense (Γ : Set A.points))
    (proper : finrank K (Submodule.span K (L '' (Γ : Set A.points))) < n)
    (projective : ∀ Y : AbelianVariety k, ∃ (J : Type) (_ : Fintype J) (v : Y.points → J → k),
      stollProjectiveEmbedding Y v)
    (homFinite : ∀ B Y : AbelianVariety k, FiniteDimensional ℚ (stollHomSpace B Y))
    (split : ∀ (R B : AbelianVariety k) (u : R.variety ⟶ B.variety) [IsMonHom u],
      Function.Surjective (mapPoints R B u) →
      ∃ (s : B.variety ⟶ R.variety) (_ : IsMonHom s) (t : ℕ), 0 < t ∧ s ≫ u = B.multiplication (t : ℤ)) :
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
  obtain ⟨r,g,F,x,hg,hi,hx,eq,spans,all⟩ := stoll_normalized_family main chart good Γ p hd L hn
  refine ⟨fun q _ T _ _ _ _ _ _ hT N hN => (all q T hT N hN).2.1 _ (stollCurvePoints C A f),r,g,F,hg,hi,?_⟩
  obtain ⟨m,P,hm,hP,cyclic⟩ := component_variety_dense F.P F.B F.f F.point F.image
  rw [← spans]
  refine stoll_dense_actual C ggk p A f hxC gen (stollMatrix chart F) hx Γ L spans chart good hn F.B P
    uniformizer irr emptySection existsSection polar fg dense proper projective (homFinite F.B) ?_
  intro H inc mon cl rep j inside largest Y π mπ ft sur contains _
  exact stoll_lift_actual main chart good F Γ p hd L hn x hx eq spans m P hm hP cyclic
    (fun R => split R F.B) H inc rep Y π (fun i h => (largest i h).trans contains)

end Q484.Curve

