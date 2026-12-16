import Q484.Geometry.SectionExtension
import Q484.Readout.ConjugateTower

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Q484.Readout
open Q484.Geometry

variable {K L F : Type} [Field K] [Field L] [Field F]

theorem embedding_mem {X : Scheme.{0}} (σ : L →+* F) (U : X.Opens)
    (x : Spec (.of L) ⟶ X) (hx : x (⊥ : PrimeSpectrum L) ∈ U) :
    (Spec.map (CommRingCat.ofHom σ) ≫ x) (⊥ : PrimeSpectrum F) ∈ U := by
  change x ((Spec.map (CommRingCat.ofHom σ)) (⊥ : PrimeSpectrum F)) ∈ U
  rw [show (Spec.map (CommRingCat.ofHom σ)) (⊥ : PrimeSpectrum F) =
    (⊥ : PrimeSpectrum L) from Subsingleton.elim _ _]
  exact hx

theorem sectionValue_embedding {X : Scheme.{0}} (σ : L →+* F) (U : X.Opens)
    (s : Γ(X, U)) (x : Spec (.of L) ⟶ X) (hx : x (⊥ : PrimeSpectrum L) ∈ U) :
    sectionValue U s (Spec.map (CommRingCat.ofHom σ) ≫ x) (embedding_mem σ U x hx) =
      σ (sectionValue U s x hx) := by
  letI : Algebra L F := σ.toAlgebra
  exact sectionValue_fieldSpecMap (K := L) (L := F) U s x (embedding_mem σ U x hx) hx

variable [Algebra K L] [Algebra K ℂ] {B : Over (Spec (.of K))} [GrpObj B]
    {e : fieldSource K ⟶ B} {ρ : Type*} [Fintype ρ] (C : RegularChart B e ρ)

theorem chartOrbit_mem (σ : L →ₐ[K] ℂ) (x : fieldRows B L)
    (hx : x.toMul.left (⊥ : PrimeSpectrum L) ∈ C.U) :
    (restrictPoints B (embeddingArrow σ) x).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ C.U :=
  embedding_mem σ.toRingHom C.U x.toMul.left hx

theorem chartOrbit_eval (σ : L →ₐ[K] ℂ) (x : fieldRows B L)
    (hx : x.toMul.left (⊥ : PrimeSpectrum L) ∈ C.U) (i : ρ) :
    C.eval (restrictPoints B (embeddingArrow σ) x).toMul (chartOrbit_mem C σ x hx) i =
      σ (C.eval x.toMul hx i) :=
  sectionValue_embedding σ.toRingHom C.U (C.coord i) x.toMul.left hx

end Q484.Readout
