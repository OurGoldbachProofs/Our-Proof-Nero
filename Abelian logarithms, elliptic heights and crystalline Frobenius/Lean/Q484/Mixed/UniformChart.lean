import Q484.Main.ExponentialDisk
import Q484.Division.ReceivingRows

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Division Q484.Main
open Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj
namespace Q484.Mixed

variable {K L I : Type} [Field K] [NormedField L] [Algebra K L]
    {A : AbelianVariety K} (E : VectorExtension A)
    (f : A.variety.left ⟶ space I K) (i : I)

set_option backward.isDefEq.respectTransparency false in
theorem receiving_chart_iff {F : Type} [Field F] [Algebra K F]
    (σ : F →ₐ[K] L) (y : E.ambientPoints F) :
    inChart ((projectAmbient E L (receivingPoints E σ y)).toMul.left ≫ f) i ↔
      ((projectAmbient E F y).toMul.left ≫ f) (⊥ : PrimeSpectrum F) ∈ U K i := by
  change ((projectAmbient E F y).toMul.left ≫ f)
      ((Spec.map (CommRingCat.ofHom σ.toRingHom)) (⊥ : PrimeSpectrum L)) ∈ U K i ↔ _
  rw [show (Spec.map (CommRingCat.ofHom σ.toRingHom)) (⊥ : PrimeSpectrum L) =
      (⊥ : PrimeSpectrum F) from Subsingleton.elim _ _]

theorem receiving_inChart_iff {F : Type} [NormedField F] [Algebra K F]
    (σ : F →ₐ[K] L) (y : E.ambientPoints F) :
    inChart ((projectAmbient E L (receivingPoints E σ y)).toMul.left ≫ f) i ↔
      inChart ((projectAmbient E F y).toMul.left ≫ f) i :=
  receiving_chart_iff E f i σ y

theorem uniform_chart {F M : Type} [Field F] [Algebra K F] [NormedField M] [Algebra K M]
    (σ : F →ₐ[K] L) (τ : F →ₐ[K] M) (y : E.ambientPoints F) :
    inChart ((projectAmbient E L (receivingPoints E σ y)).toMul.left ≫ f) i ↔
      inChart ((projectAmbient E M (receivingPoints E τ y)).toMul.left ≫ f) i :=
  (receiving_chart_iff E f i σ y).trans (receiving_chart_iff E f i τ y).symm

end Q484.Mixed
