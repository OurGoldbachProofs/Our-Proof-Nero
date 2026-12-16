import Q484.Curve.StollDenseThreshold
import Q484.Curve.StollHomRank
import Q484.Curve.StollExactLieDimension
import Q484.Curve.StollDimensionMaximal
namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank TopologicalSpace Module MvPolynomial
open scoped CategoryTheory.MonObj
attribute [local instance] schemePointZariski pointZariski Lie.localAlgebra

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
variable (C : Over (Spec (.of k))) [IsProper C.hom] [IsIntegral C.left]
local notation "Pts" => (fieldSource k ⟶ C)

set_option maxHeartbeats 2400000 in
theorem stoll_dense_actual
    {c : ℕ → ℕ → ℝ} (ggk : GGKUniform stollVeryAmple c)
    {K σ ι₀ : Type} {n : ℕ} [NontriviallyNormedField K] [CharZero K] [CompleteSpace K] [Algebra k K] [Fintype ι₀]
    [Algebra.IsAlgebraic ℚ k] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    
    (A : AbelianVariety k) (f : C ⟶ A.variety)
    (hxC : topologicalKrullDim C.left ≤ 1)
    (gen : ∀ (Z : Over (Spec (.of k))) [GrpObj Z] [IsCommMonObj Z]
      (i : Z ⟶ A.variety) [IsMonHom i] [IsClosedImmersion i.left],
      (∀ x y, ∃ z : fieldSource k ⟶ Z, z ≫ i =
        (stollCurvePoints C A f x - stollCurvePoints C A f y).toMul) → Surjective i.left)
    (M : Matrix (Fin n) ι₀ (MvPolynomial σ k)) {x : σ → K} (hx : AlgebraicIndependent k x)
    (Γ : AddSubgroup A.points) (L : A.points →+ ((Fin n) → K))
    (spans : columnsAt M x = Submodule.span K (L '' (Γ : Set A.points)))
    (chart : A.parameters (Fin n)) (good : A.goodParameters chart) (hn : A.normalizedLog p chart L)
    (B : AbelianVariety k) (P : B.points)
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
    (homFinite : ∀ Y : AbelianVariety k, FiniteDimensional ℚ (stollHomSpace B Y))
    (augmented : ∀ (H : StollSubgroups A → AbelianVariety k)
      (inc : ∀ i, (H i).variety ⟶ A.variety) [∀ i, IsMonHom (inc i)] [∀ i, IsClosedImmersion (inc i).left],
      (∀ i, subgroupPoints (H i) A (inc i) = i.val) → ∀ j : StollSubgroups A,
    (∀ v ∈ subgroupLie (H j) A (inc j) chart, algebraMap k K ∘ v ∈ columnsAt M x) →
    (∀ i, (∀ v ∈ subgroupLie (H i) A (inc i) chart, algebraMap k K ∘ v ∈ columnsAt M x) →
      subgroupPoints (H i) A (inc i) ≤ subgroupPoints (H j) A (inc j)) →
    ∀ (Y : AbelianVariety k) (π : A.variety ⟶ Y.variety) [IsMonHom π]
      [LocallyOfFiniteType π.left] [Surjective π.left],
      subgroupPoints (H j) A (inc j) ≤ (mapPoints A Y π).ker →
      LinearMap.ker (factorDifferential Y A π) = LinearMap.range (factorDifferential A (H j) (inc j)) →

      ∀ y ∈ mapPoints A Y π '' logPreimage Γ L K,
        ∃ (g : B.variety ⟶ Y.variety) (_ : IsMonHom g) (t : ℕ),
          0 < t ∧ mapPoints B Y g P = t • y) :
    ∃ (H : StollSubgroups A → AbelianVariety k)
      (inc : ∀ i, (H i).variety ⟶ A.variety) (mon : ∀ i, IsMonHom (inc i)),
    letI := mon
    (∀ i, IsClosedImmersion (inc i).left) ∧ (∀ i, subgroupPoints (H i) A (inc i) = i.val) ∧
    ∃ j : StollSubgroups A,
    (∀ v ∈ subgroupLie (H j) A (inc j) chart, algebraMap k K ∘ v ∈ columnsAt M x) ∧
    (∀ i, (∀ v ∈ subgroupLie (H i) A (inc i) chart, algebraMap k K ∘ v ∈ columnsAt M x) →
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
        (stollLinearDegree v (Set.range (mapPoints A Y π ∘ stollCurvePoints C A f))))) ^ (1 + finrank ℚ (stollHomSpace B Y)) := by
  obtain ⟨H,inc,mon,closed,rep,origin,add⟩ := stoll_scheme_all_subgroups K p A chart
  letI := mon
  letI := closed
  refine ⟨H,inc,mon,closed,rep,?_⟩
  obtain ⟨j,inside,contained,maximum⟩ := maximal_lie_subgroup M hx Γ L spans
    (fun i => subgroupPoints (H i) A (inc i)) (fun i => subgroupLie (H i) A (inc i) chart)
    origin (fun i j => (add i j).imp fun _ h => h.1) (subgroup_faithful A chart good H inc add)
    (fun i => subgroup_tangent (H i) A (inc i) chart good p L hn)
  have largest (i : StollSubgroups A) (hi : ∀ v ∈ subgroupLie (H i) A (inc i) chart,
      algebraMap k K ∘ v ∈ columnsAt M x) :=
    (maximum i (fun w hw => (algebraic_part_test M hx w).mp (hi w hw))).2
  obtain ⟨D₀,φ,mφ,finφ,surφ,etφ⟩ := polar (H j) (inc j)
  obtain ⟨Y,π,mπ,ft,sur,hcontains,eq,_⟩ := stoll_polar_quotient A (H j) D₀ (inc j) φ
  have threshold := stoll_dense_threshold p A (H j) Y (inc j) π Γ fg dense chart good L hn proper
    (by rw [← spans]; exact inside) eq
  have hy := stoll_lie_dimension K p Y (stoll_quotient_codimension A (H j) Y (inc j) π chart good eq threshold)
  obtain ⟨J,fin,v,embedding⟩ := projective Y
  letI := fin
  letI := homFinite Y
  refine ⟨j,inside,largest,contained,Y,π,mπ,ft,sur,hcontains,eq,hy,J,fin,v,embedding,?_⟩
  have dim := stoll_exact_lie_dimension K p A (H j) Y (inc j) π chart good eq
  have edim : n - finrank k (subgroupLie (H j) A (inc j) chart) = finrank k (lieSpace Y.variety Y.origin) := by omega
  rw [edim]
  exact stoll_projective_rank C ggk A Y f π hxC hy gen Γ L _
    (stoll_hom_rank B Y P _ (augmented H inc rep j inside largest Y π hcontains eq))
    uniformizer irr emptySection existsSection v embedding

end Q484.Curve


