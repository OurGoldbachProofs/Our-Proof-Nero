import Q484.Main.MarkedTowerBound
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Classical TensorProduct
open MvPolynomial Matrix Module Asymptotics Q484.Criterion
namespace Q484.Main
open Q484.Arch Q484.TangentBase Q484.Spread Q484.Geometry Q484.Stopping Q484.Readout Q484.Scales Q484.Upper

variable {K Ω : Type} [Field K] [nf : NumberField K] [Field Ω] [CharZero Ω]
    [Algebra K Ω] [ac : IsAlgClosure K Ω] {A : AbelianVariety K}
    {n : ℕ} [Nonempty (Fin n)]
    {M : Type} [NontriviallyNormedField M] [CharZero M] [Algebra K M]
    [Algebra K ℂ] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]

set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

open Topology Q484.Projection Q484.Projection.ProjectiveChart Q484.AddChange
attribute [local instance] sectionAlgebra
include ac nf in
/-- Fix the chart and its receiving bound before shrinking the logarithm.
For every such choice one mark supplies the relation and the entire
tower, including sampled letters before any shear-stability assertion. -/
theorem projective_towerBound (E : VectorExtension A)
    (cd : ∀ R : E.points, DenseRange (fun j : ℤ =>
      pointSupport A.variety (j • E.project (fieldSource K) R).toMul) →
      CD17 A (E.project (fieldSource K) R) Ω)
    (him : ∃ i : K, i^2 = -1)
    (hMilne : A.MilneFiniteFlat)
    (hg : Q484.Division.milneGoodModel A)
    (het : letI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
           letI : IsGalois K Ω := { }
           Q484.Division.milneNormalization Ω A)
    (params : E.parameters (Fin n)) (good : chartGood params)
    (exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ)
    (hexp : complexExponential E exp) (onto : Function.Surjective exp)
    (basis : Module.Basis (Fin n) ℤ exp.ker)
    (comparison : (ℂ ⊗[ℤ] exp.ker) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (inclusion : ∀ x : exp.ker, comparison (1 ⊗ₜ[ℤ] x) = (x : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin)))
    {p : ℕ} (hp : p.Prime)
    (eₚ : (Fin n → M) → E.ambientPoints M) (l : E.points →+ (Fin n → M))
    (presentation : sampledPresentationBound Ω p eₚ l params good) :
    ∃ (Z : E.total.left.Opens) (J : Type) (_ : Fintype J) (Y : J → Γ(E.total.left,Z)) (H : ℝ),
    0 < H ∧ IsAffineOpen Z ∧ Function.Surjective (MvPolynomial.aeval (R := K) Y) ∧
    (∃ (d : ℕ) (F : A.variety.left ⟶ space (Veronese.Coord (Fin d)) K),
      IsClosedImmersion F ∧ F ≫ projection (Veronese.Coord (Fin d)) K = A.variety.hom ∧
      F ⁻¹ᵁ U K none ≠ ⊥ ∧ Nonempty (F ⁻¹ᵁ U K none) ∧
      Z = E.projection.left ⁻¹ᵁ (F ⁻¹ᵁ U K none)) ∧ ∀ W ∈ 𝓝 (0 : Fin n → M),
      ∃ (R : E.points) (f : MvPolynomial (Fin n) ℚ),
      DenseRange (fun j : ℤ => pointSupport A.variety
        (j • E.project (fieldSource K) R).toMul) ∧
      f ≠ 0 ∧ aeval (l R) f = 0 ∧
      eₚ (l R) = restrictPoints E.total (fieldPointArrow K M) R ∧
      (∀ t : M, ‖t‖ ≤ 1 → t • l R ∈ W) ∧
      (∀ N : ℕ, ¬ p ∣ N →
        N • eₚ ((N : M)⁻¹ • l R) = restrictPoints E.total (fieldPointArrow K M) R ∧
        ∀ j : ℕ, eₚ (((j : M) / (N : M)) • l R) = j • eₚ ((N : M)⁻¹ • l R)) ∧
      uniformReceiving (Ω := Ω) E eₚ (l R) Z Y H p R ∧
      ∃ (r : ℤ) (hx : pointSupport E.total (r • R).toMul ∈ Z),
        sampledModelBound (receivingRegular E Z Y hx) params good R ∧
        selectedTowerBound (Ω := Ω) E R params good exp basis f p eₚ (l R)
          (receivingRegular E Z Y hx) H := by
  obtain ⟨m,u,i,hu,he,hm,hV,s,hs,q,hq,happ,a,b,t₀,w,δ,hδ,hdense,hbounds,hgen,
    haff,hall,F,closed,hF,hopen,hne,H,hH,select⟩ := presentation
  let Z := E.projection.left ⁻¹ᵁ A.variety.left.basicOpen δ
  let Y := totalCoords E hV δ s hs
    (localizedFamily δ t₀ w)
  have hn : F ⁻¹ᵁ U K none ≠ ⊥ := by
    intro h
    obtain ⟨x,hx⟩ := hne.some
    rw [h] at hx
    exact hx
  refine ⟨Z,_,inferInstance,Y,H,hH,haff,hall,⟨m,F,closed,hF,hn,hne,?_⟩,?_⟩
  · rw [hopen]
  intro W hW
  obtain ⟨R,f,hd,hf,hz,hpR,small,div,recv,r,hx,model⟩ := select W hW
  refine ⟨R,f,hd,hf,hz,hpR,small,div,recv,r,hx,model,?_⟩
  exact sampled_selectionBound E R hd (cd R hd) him hMilne hg het params good exp hexp onto
    basis comparison inclusion f hf hp eₚ (l R) (receivingRegular E Z Y hx) H recv model

end Q484.Main
