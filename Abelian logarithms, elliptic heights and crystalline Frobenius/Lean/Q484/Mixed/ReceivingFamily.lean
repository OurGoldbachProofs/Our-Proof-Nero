import Q484.Mixed.MixedClosurePoint
import Q484.Mixed.ClosureCompatible
import Q484.Mixed.ClosurePadic

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Mixed
open Q484.Geometry MvPolynomial NumberField IsDedekindDomain

theorem receiving_family {K F L I T S : Type} [Field K] [NumberField K]
    [Field F] [Algebra K F] [NumberField F] [FiniteDimensional K F]
    [NontriviallyNormedField L] [Algebra K L] [IsAlgClosed L]
    [CharZero L] [IsUltrametricDist L] [CompleteSpace L] {p : ℕ} [Fact p.Prime]
    [NormedAlgebra ℚ_[p] L] [IsScalarTower ℚ ℚ_[p] L] [Fintype I]
    {A : AbelianVariety K} (E : VectorExtension A) (c : E.parameters I)
    (l : E.points →+ (I → L)) (hl : E.normalizedLog p c l)
    (g : Kˣ →* Multiplicative L) (hg : NormalizedLog p (algebraMap K L) g)
    (R : E.points × Additive (T → Kˣ))
    (P : MvPolynomial (I ⊕ T) ℚ)
    (hz : aeval (Sum.elim (l R.1) (fun i => (g (R.2.toMul i)).toAdd)) P = 0)
    (v : S → HeightOneSpectrum (𝓞 F))
    [∀ s, (v s).asIdeal.LiesOver (Division.markedPlace (algebraMap K L))] :
    ∃ σ : S → F →ₐ[K] L, ∃ x : ∀ s, I ⊕ T → closureField (σ s),
      ∀ s, letI := closureFieldAlgebra (σ s)
      DenseRange (algebraMap F (closureField (σ s))) ∧
      (∀ a : F, ‖algebraMap F (closureField (σ s)) a‖ ≤ 1 → (v s).valuation F a ≤ 1) ∧
      (closureField (σ s)).val ∘ x s =
        Sum.elim (l R.1) (fun i => (g (R.2.toMul i)).toAdd) ∧
      aeval (x s) P = 0 := by
  choose σ hs using fun s => exists_marked_embedding (K := K) (L := L) (v s)
  choose x hx he using fun s => mixed_closure_point E c l hl g hg R (σ s) P hz
  exact ⟨σ, x, fun s => ⟨closureField_algebraMap_dense (σ s),
    closureField_compatible (σ s) (v s) (hs s), hx s, he s⟩⟩

end Q484.Mixed
