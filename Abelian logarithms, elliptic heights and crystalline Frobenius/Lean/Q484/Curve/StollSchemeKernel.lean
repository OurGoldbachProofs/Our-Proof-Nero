import Q484.Curve.SubgroupFaithful
import Q484.Curve.StollSchemeProjective
import Q484.Curve.StollKernel
import Q484.Curve.SubgroupTangent

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank TopologicalSpace Module MvPolynomial
open scoped CategoryTheory.MonObj
attribute [local instance] schemePointZariski pointZariski Lie.localAlgebra

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
variable (C : Over (Spec (.of k))) [IsProper C.hom] [IsIntegral C.left]
local notation "Pts" => (fieldSource k ⟶ C)

set_option maxHeartbeats 2400000 in
theorem stoll_scheme_kernel
    {c : ℕ → ℕ → ℝ} (ggk : GGKUniform stollVeryAmple c)
    {K σ ι₀ I B J : Type} {n : ℕ} [NontriviallyNormedField K] [CharZero K] [CompleteSpace K] [Algebra k K] [Fintype ι₀] [Fintype J]
    [Algebra.IsAlgebraic ℚ k] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    [AddCommGroup B] [Module ℚ B]
    (A Y : AbelianVariety k) (f : C ⟶ A.variety) (π : A.variety ⟶ Y.variety)
    [IsMonHom π] [LocallyOfFiniteType π.left] [Surjective π.left]
    (hxC : topologicalKrullDim C.left ≤ 1)
    (hy : 1 < topologicalKrullDim Y.variety.left)
    (gen : ∀ (Z : Over (Spec (.of k))) [GrpObj Z] [IsCommMonObj Z]
      (i : Z ⟶ A.variety) [IsMonHom i] [IsClosedImmersion i.left],
      (∀ x y, ∃ z : fieldSource k ⟶ Z, z ≫ i =
        (stollCurvePoints C A f x - stollCurvePoints C A f y).toMul) → Surjective i.left)
    (M : Matrix (Fin n) ι₀ (MvPolynomial σ k)) {x : σ → K} (hx : AlgebraicIndependent k x)
    (Γ : AddSubgroup A.points) (L : A.points →+ ((Fin n) → K))
    (spans : columnsAt M x = Submodule.span K (L '' (Γ : Set A.points)))
    (chart : A.parameters (Fin n)) (good : A.goodParameters chart) (hn : A.normalizedLog p chart L)
    (H : I → AbelianVariety k) (inc : ∀ i, (H i).variety ⟶ A.variety) [∀ i, IsMonHom (inc i)]
    [∀ i, IsClosedImmersion (inc i).left]
    (j : I) (pb : IsPullback (inc j).left (H j).variety.hom π.left Y.origin.left)
    (inside : ∀ v ∈ subgroupLie (H j) A (inc j) chart, algebraMap k K ∘ v ∈ columnsAt M x)
    (largest : ∀ i, (∀ v ∈ subgroupLie (H i) A (inc i) chart, algebraMap k K ∘ v ∈ columnsAt M x) →
      subgroupPoints (H i) A (inc i) ≤ subgroupPoints (H j) A (inc j))
    (origin : ∃ i, subgroupLie (H i) A (inc i) chart = ⊥)
    (add : ∀ i j, ∃ s, subgroupLie (H s) A (inc s) chart = subgroupLie (H i) A (inc i) chart ⊔ subgroupLie (H j) A (inc j) chart ∧
      subgroupPoints (H i) A (inc i) ≤ subgroupPoints (H s) A (inc s) ∧
      subgroupPoints (H j) A (inc j) ≤ subgroupPoints (H s) A (inc s))
    (P : B)
    (D : Submodule ℚ (B →ₗ[ℚ] (TensorProduct ℤ ℚ Y.points))) [FiniteDimensional ℚ D]
    (G : (TensorProduct ℤ ℚ Y.points) → Submodule ℚ (B × (TensorProduct ℤ ℚ Y.points)))
    (T : (TensorProduct ℤ ℚ Y.points) → Submodule k ((σ → k) × ((Fin n) → k))) (idx : (TensorProduct ℤ ℚ Y.points) → I)
    (Z : (TensorProduct ℤ ℚ Y.points) → Submodule k (lieSpace Y.variety Y.origin))
    (data : ∀ b₀ ∈ ((rationalTensor Y.points).comp (mapPoints A Y π)) '' logPreimage Γ L K,
      (∀ y, ∃ z, (y,z) ∈ T b₀) ∧
      (∀ w, ((0 : σ → k),w) ∈ T b₀ ↔ w ∈ subgroupLie (H (idx b₀)) A (inc (idx b₀)) chart) ∧
      (∃ (m : ℕ) (N : Matrix (Fin n) (Option ι₀) (MvPolynomial (Fin m) k)) (u : Fin m → K),
        AlgebraicIndependent k u ∧
        (∀ i j, aeval u (N i (some j)) = aeval x (M i j)) ∧
        (fun i => aeval u (N i none)) ∈ columnsAt M x ∧
        ∀ y z, (y,z) ∈ T b₀ → ∃ v : Fin m → k,
          (∀ i j, aeval v (N i (some j)) = aeval y (M i j)) ∧
          ∀ i, aeval v (N i none) = z i) ∧
      (∃ c : ℚ, c ≠ 0 ∧ (c • P,c • b₀) ∈ G b₀) ∧
      (∀ a ∈ Z b₀, ∃ w, ((0 : σ → k),w) ∈ T b₀ ∧ factorDifferential Y A π ((lieParameterEquiv A chart good).symm w) = a) ∧
      (finrank k (Z b₀) = 0 → ∀ w : (TensorProduct ℤ ℚ Y.points), ((0 : B),w) ∈ G b₀ →
        ∃ n : ℕ, 0 < n ∧ n • w = 0) ∧
      (∀ b : B, ∃ w, (b,w) ∈ G b₀) ∧
      (∀ f : B →ₗ[ℚ] (TensorProduct ℤ ℚ Y.points), (∀ b w, (b,w) ∈ G b₀ ↔ f b = w) → f ∈ D))
    [Algebra k C.left.functionField]
    [∀ x : Pts, IsDiscreteValuationRing (stollStalk C x)]

    [∀ x : Pts, IsScalarTower k (stollStalk C x) C.left.functionField]
    (uniformizer : ∀ x : Pts, stollStalk C x) (irr : ∀ x, Irreducible (uniformizer x))

    (emptySection : ∃ D, stollSections C uniformizer irr D = ⊥)
    (existsSection : ∃ bound : ℤ, ∀ D, bound ≤ stollDegree D → stollSections C uniformizer irr D ≠ ⊥)
    (v : Y.points → J → k) (embedding : stollProjectiveEmbedding Y v) :
    ∃ w : J → C.left.functionField, ∃ R : Pts →₀ ℤ, (∀ x, ∃ i, v (mapPoints A Y π (stollCurvePoints C A f x)) i ≠ 0 ∧
      ∃ h : w i ≠ 0, R x = stollPrincipal C hxC uniformizer irr (Units.mk0 (w i) h)⁻¹ x) ∧
    stollLinearDegree v (Set.range (mapPoints A Y π ∘ stollCurvePoints C A f)) ≤ (stollDegree R).toNat ∧
    (commonZeros Γ (stollCurvePoints C A f) L K).Finite ∧
    ((commonZeros Γ (stollCurvePoints C A f) L K).ncard : ℝ) ≤
      (stollDegree R).toNat *
      (max 1 (c (finrank k (lieSpace Y.variety Y.origin))
        (stollLinearDegree v (Set.range (mapPoints A Y π ∘ stollCurvePoints C A f))))) ^ (1 + finrank ℚ D) := by
  obtain ⟨m,chartY,goodY⟩ := Y.exists_goodParameters
  letI : FiniteDimensional k (lieSpace Y.variety Y.origin) :=
    FiniteDimensional.of_injective (lieParameterEquiv Y chartY goodY).toLinearMap
      (lieParameterEquiv Y chartY goodY).injective
  refine stoll_scheme_projective C ggk A Y f π hxC hy gen M hx Γ L spans
    (fun i => subgroupPoints (H i) A (inc i)) (fun i => subgroupLie (H i) A (inc i) chart)
    origin (fun i j => (add i j).imp fun _ h => h.1) (subgroup_faithful A chart good H inc add) (fun i => subgroup_tangent (H i) A (inc i) chart good p L hn)
    P ((factorDifferential Y A π).comp (lieParameterEquiv A chart good).symm.toLinearMap)
    ?_ ?_ D G T idx Z data uniformizer irr emptySection existsSection v embedding
  · intro h hh mx
    rw [stoll_kernel_points (H j) A Y (inc j) π pb]
    exact le_antisymm (mx j inside) (largest h hh)
  · intro h eq
    exact stoll_kernel_lie (H h) A Y (inc h) π chart good eq.ge

end Q484.Curve


