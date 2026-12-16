import Q484.Local.GeometricLabels
import Q484.Main.UniformReceiving
import Q484.Main.ChosenGrid
import Q484.Main.CommonChart

open Q484.Projection Q484.Projection.ProjectiveChart Q484.Division Q484.Local
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Spread Filter Topology
open scoped CategoryTheory.MonObj TensorProduct Classical
namespace Q484.Main
open Q484.Readout Q484.TangentBase MvPolynomial
attribute [local instance] sectionAlgebra VectorExtension.ambientTopology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000
set_option maxRecDepth 4096

/-- Presentation of the total space with uniform control at the receiving
place, available for arbitrarily small marked multiples on this model. -/
def receivingChart {K L : Type} [Field K] [NumberField K]
    [NontriviallyNormedField L] [CharZero L] [Algebra K L]
    (Ω : Type) [Field Ω] [CharZero Ω] [Algebra K Ω] (p : ℕ)
    {A : AbelianVariety K} (E : VectorExtension A) {n : ℕ}
    (e : (Fin n → L) → E.ambientPoints L) (l : E.points →+ (Fin n → L)) : Prop :=
    ∃ (m₀ : ℕ) (u₀ : A.variety.left ⟶ space (Fin m₀) K) (i : Fin m₀),
      IsClosedImmersion u₀ ∧ u₀ ≫ projection (Fin m₀) K = A.variety.hom ∧
      pointSupport A.variety A.origin ∈ u₀ ⁻¹ᵁ U K i ∧
      ∃ (hV : IsAffineOpen (u₀ ⁻¹ᵁ U K i))
        (s : (u₀ ⁻¹ᵁ U K i).toScheme ⟶ E.total.left)
        (hs : s ≫ E.projection.left = (u₀ ⁻¹ᵁ U K i).ι)
        (q : poly K i →ₐ[K] Γ(A.variety.left,u₀ ⁻¹ᵁ U K i)),
        Function.Surjective q ∧ (∀ p, q p = u₀.app (U K i) (chartEquiv K i p)) ∧
        ∃ (a b : ℕ) (t₀ : Fin a → Γ(A.variety.left,u₀ ⁻¹ᵁ U K i))
          (w : Fin b → Γ(A.variety.left,u₀ ⁻¹ᵁ U K i)) (δ : Γ(A.variety.left,u₀ ⁻¹ᵁ U K i)),
          δ ≠ 0 ∧ Dense (A.variety.left.basicOpen δ : Set A.variety.left) ∧
          SectionBounds K (fun j => q (X j)) t₀ w δ ∧
          Function.Surjective (aeval (R := K) (localizedFamily δ t₀ w)) ∧
          IsAffineOpen (E.projection.left ⁻¹ᵁ A.variety.left.basicOpen δ) ∧
          Function.Surjective (aeval (R := K) (totalCoords E hV δ s hs (localizedFamily δ t₀ w))) ∧
          ∃ f : A.variety.left ⟶ space (Veronese.Coord (Fin m₀)) K, IsClosedImmersion f ∧
            f ≫ projection (Veronese.Coord (Fin m₀)) K = A.variety.hom ∧
            f ⁻¹ᵁ U K none = A.variety.left.basicOpen δ ∧ Nonempty (f ⁻¹ᵁ U K none) ∧
      let Z := E.projection.left ⁻¹ᵁ A.variety.left.basicOpen δ
      let Y := totalCoords E hV δ s hs (localizedFamily δ t₀ w)
    ∃ B : ℝ, 0 < B ∧ ∀ W ∈ 𝓝 (0 : Fin n → L),
      ∃ (P : E.points) (g : MvPolynomial (Fin n) ℚ),
        DenseRange (fun m : ℤ => pointSupport A.variety
          (m • E.project (fieldSource K) P).toMul) ∧
        g ≠ 0 ∧ aeval (l P) g = 0 ∧
        e (l P) = restrictPoints E.total (fieldPointArrow K L) P ∧
        (∀ t : L, ‖t‖ ≤ 1 → t • l P ∈ W) ∧
        (∀ N : ℕ, ¬ p ∣ N →
          N • e ((N : L)⁻¹ • l P) = restrictPoints E.total (fieldPointArrow K L) P ∧
          ∀ j : ℕ, e (((j : L) / (N : L)) • l P) = j • e ((N : L)⁻¹ • l P)) ∧
        uniformReceiving (Ω := Ω) E e (l P) Z Y B p P

theorem receiving_chart (p : ℕ) [Fact p.Prime]
    {K : Type} [Field K] [NumberField K]
    (L : Type) [NontriviallyNormedField L] [CompleteSpace L]
    [CharZero L] [NormedAlgebra ℚ_[p] L] [Algebra K L] [IsAlgClosed L]
    {A : AbelianVariety K} (E : VectorExtension A) {n : ℕ}
    (a : E.parameters (Fin n)) (hc : E.goodParameters a)
    (e : (Fin n → L) → E.ambientPoints L) (he : ContinuousAt e 0) (he0 : e 0 = 0)
    (ha : ∀ᶠ z in 𝓝 (0 : (Fin n → L) × (Fin n → L)), e (z.1 + z.2) = e z.1 + e z.2)
    (hd : HasFDerivAt (E.ambientCoord a ∘ e) (ContinuousLinearMap.id L (Fin n → L)) 0)
    (han : AnalyticAt L (E.ambientCoord a ∘ e) 0)
    (cor : corpetModel) (dense : Dense {z : L | IsAlgebraic ℚ_[p] z}) (l : E.points →+ (Fin n → L))
    (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra K Ω]
    [Algebra.IsAlgebraic K Ω] [Algebra Ω L] [IsScalarTower K Ω L] [Nonempty (Fin n)]
    (hu : (baseChangeExtension Ω E).universal)
    (haΩ : (baseChangeExtension Ω E).goodParameters (changeChart Ω a))
    (hclass : Q484.Rank.BostDimension (baseChangeAbelian Ω A))
    (projective : ProjectiveEmbedding A) (finite : A.MilneFiniteFlat)
    (count : powerTorsionSource K L)
    (choose : ∀ W ∈ 𝓝 (0 : Fin n → L),
      ∃ (P : E.points) (g : MvPolynomial (Fin n) ℚ),
        DenseRange (fun m : ℤ => pointSupport A.variety
          (m • E.project (fieldSource K) P).toMul) ∧
        g ≠ 0 ∧ aeval (l P) g = 0 ∧
        e (l P) = restrictPoints E.total (fieldPointArrow K L) P ∧
        (∀ t : L, ‖t‖ ≤ 1 → t • l P ∈ W) ∧
        ∀ N : ℕ, ¬ p ∣ N →
          N • e ((N : L)⁻¹ • l P) = restrictPoints E.total (fieldPointArrow K L) P ∧
          ∀ j : ℕ, e (((j : L) / (N : L)) • l P) = j • e ((N : L)⁻¹ • l P)) :
    receivingChart Ω p E e l := by
  unfold receivingChart
  obtain ⟨m,u,i,hu',heq,hmem,hV,s,hs,q,hq,happ,a₀,b,t₀,w,δ,hδ,hdense,hbounds,hgen,
    haff,hall,f,closed,hf,hopen,hne⟩ := common_chart E projective
  refine ⟨m,u,i,hu',heq,hmem,hV,s,hs,q,hq,happ,a₀,b,t₀,w,δ,hδ,hdense,hbounds,hgen,
    haff,hall,f,closed,hf,hopen,hne,?_⟩
  have incl : E.projection.left ⁻¹ᵁ (f ⁻¹ᵁ U K none) ≤
      E.projection.left ⁻¹ᵁ A.variety.left.basicOpen δ := by rw [hopen]
  exact chosen_grid p L E a hc e he he0 ha hd han f hf none _ incl haff
    (totalCoords E hV δ s hs (localizedFamily δ t₀ w)) hall cor dense l Ω hu haΩ hclass
    (geometricCounts (closedTorsion_of_power count)) hne finite choose

end Q484.Main

