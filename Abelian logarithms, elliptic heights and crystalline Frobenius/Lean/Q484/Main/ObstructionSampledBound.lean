import Q484.Main.SampledModelBound
import Q484.Main.ObstructionGrid
open Q484.Projection Q484.Projection.ProjectiveChart Q484.Division Q484.Local
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Spread Filter Topology
open scoped CategoryTheory.MonObj TensorProduct Classical
namespace Q484.Main
open Q484.Readout Q484.TangentBase MvPolynomial
attribute [local instance] sectionAlgebra VectorExtension.ambientTopology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000
set_option maxRecDepth 4096


open Q484.AddChange Q484.PositiveSection


def sampledPresentationBound {K L : Type} [Field K] [NumberField K] [Algebra K ℂ]
    [NontriviallyNormedField L] [CharZero L] [Algebra K L]
    (Ω : Type) [Field Ω] [CharZero Ω] [Algebra K Ω] (p : ℕ)
    {A : AbelianVariety K} {E : VectorExtension A} {n : ℕ}
    (e : (Fin n → L) → E.ambientPoints L) (l : E.points →+ (Fin n → L))
    (c : E.parameters (Fin n)) (good : chartGood c) : Prop :=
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
        uniformReceiving (Ω := Ω) E e (l P) Z Y B p P ∧
        ∃ (r : ℤ) (hx : pointSupport E.total (r • P).toMul ∈ Z),
          sampledModelBound (receivingRegular E Z Y hx) c good P

/-- A failure gives a single marked presentation in the coordinate basis
dual to the chosen differentials, with the initial section retained. -/
theorem obstruction_sampledBound (bost : bostPeriodComparison) (failure : ¬ allPlacesUniversalLogarithm) :
    ∃ (Ω : Type) (_ : Field Ω) (_ : CharZero Ω) (_ : IsAlgClosed Ω)
      (_ : Algebra.IsAlgebraic ℚ Ω) (p : ℕ) (_ : Fact p.Prime)
      (L : Type) (_ : NontriviallyNormedField L) (_ : CharZero L)
      (_ : NormedAlgebra ℚ_[p] L) (_ : CompleteSpace L) (_ : IsAlgClosed L)
      (_ : Algebra Ω L) (K : Type) (_ : Field K) (_ : NumberField K)
      (_ : Algebra K Ω) (_ : IsAlgClosure K Ω) (_ : Algebra K L)
      (_ : IsScalarTower K Ω L) (_ : Algebra K ℂ) (_ : Algebra Ω ℂ)
      (_ : IsScalarTower K Ω ℂ) (A : AbelianVariety K) (E : VectorExtension A)
      (n : ℕ) (_ : Nonempty (Fin n)) (c : E.parameters (Fin n))
      (l : E.points →+ (Fin n → L)),
      Dense {z : L | IsAlgebraic ℚ_[p] z} ∧ (∃ i : K, i^2 = -1) ∧
      E.universal ∧ (baseChangeExtension Ω E).universal ∧ E.goodParameters c ∧
      (baseChangeExtension Ω E).goodParameters (changeChart Ω c) ∧
      E.normalizedLog p c l ∧
      (∀ [Algebra K ℂ], bostPeriods E) ∧
    let V := lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin)
    ∃ (exp : V →+ fieldRows E.total ℂ) (basis : Module.Basis (Fin n) ℤ exp.ker)
      (comparison : (ℂ ⊗[ℤ] exp.ker) ≃ₗ[ℂ] V) (good : chartGood c),
      let t := baseCoordinates ℂ c good
      Function.Surjective exp ∧ Q484.Arch.complexExponential E exp ∧
      (∀ x : exp.ker, comparison (1 ⊗ₜ[ℤ] x) = (x : V)) ∧
      (∀ x, t x = chartDerivative (baseChart ℂ c) x) ∧
      (∀ i j, Lie.eval _ _ (t.symm (Pi.single i 1)) ((baseChart ℂ c).germ j) =
        if j = i then 1 else 0) ∧
      ∃ e : (Fin n → L) → E.ambientPoints L, ContinuousAt e 0 ∧ e 0 = 0 ∧
        (∀ᶠ z in 𝓝 (0 : (Fin n → L) × (Fin n → L)), e (z.1 + z.2) = e z.1 + e z.2) ∧
        HasFDerivAt (E.ambientCoord c ∘ e) (ContinuousLinearMap.id L (Fin n → L)) 0 ∧
        (∀ {b : ℕ} (D : E.parameters (Fin b)), AnalyticAt L (E.ambientCoord D ∘ e) 0) ∧
      (ProjectiveEmbedding A → A.MilneFiniteFlat →
      Q484.Rank.BostDimension (baseChangeAbelian Ω A) →
      powerTorsionSource K L → corpetModel → GGKComparison (K := K) A →
      (∀ {m : ℕ} (u : A.variety.left ⟶ space (Fin m) K) [IsClosedImmersion u]
        (i : Fin m) (q : poly K i →ₐ[K] Γ(A.variety.left,u ⁻¹ᵁ U K i)), Q484.ChartFull.characterSection84 E u i q) →
        sampledPresentationBound Ω p e l c good) := by
  obtain ⟨Ω,_,_,_,_,p,_,L,_,_,_,_,_,_,K,_,_,_,_,_,_,_,_,_,A,E,n,ne,c,l,
    dense,hi,hu,hgu,hc,hgc,hl,periods,exp,basis,comparison,t,onto,hexp,inc,ht,hev,
    e,he,h0,ha,hder,han,model⟩ := obstruction_grid bost failure
  have good : chartGood c := hc
  have ht' : t = baseCoordinates ℂ c good := LinearEquiv.ext ht
  have eval' : ∀ i j, Lie.eval _ _ ((baseCoordinates ℂ c good).symm (Pi.single i 1))
      ((baseChart ℂ c).germ j) = if j = i then 1 else 0 := by
    rw [← ht']
    exact hev
  refine ⟨Ω,inferInstance,inferInstance,inferInstance,inferInstance,p,inferInstance,
    L,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    K,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,A,E,n,ne,c,l,dense,hi,hu,hgu,hc,hgc,hl,periods,
    exp,basis,comparison,good,onto,hexp,inc,(fun _ => rfl),eval',e,he,h0,ha,hder,han,?_⟩
  intro projective finite dim count cor hg fw
  exact sampled_markBound c good (model projective finite dim count cor) hg fw

end Q484.Main
