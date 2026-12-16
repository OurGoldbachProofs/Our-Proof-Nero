import Mathlib

namespace Q484.CrystalFull

open scoped Pointwise
attribute [local instance] Ideal.Quotient.field
set_option backward.isDefEq.respectTransparency false

private theorem residue_conjugate {F k L : Type*} [Field F] [Field k] [Field L]
    [Algebra F k] [Algebra F L] [Normal F L] (u v : k →ₐ[F] L) :
    ∃ τ : L ≃ₐ[F] L, ∀ x, τ (u x) = v x := by
  letI : Algebra k L := u.toRingHom.toAlgebra
  letI : IsScalarTower F k L := IsScalarTower.of_algebraMap_eq fun x => (u.commutes x).symm
  let τ := AlgEquiv.ofBijective (v.liftNormal L) (AlgHom.normal_bijective F L L _)
  exact ⟨τ, fun x => v.liftNormal_commutes L x⟩

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (G : Type*) [Group G] [MulSemiringAction G B] [SMulCommClass G A B]
    (P : Ideal A) (Q : Ideal B) [P.IsMaximal] [Q.IsMaximal] [Q.LiesOver P] {ι k : Type*} [Field k] [Algebra (A ⧸ P) k]

private theorem align_with_stabilizer [Normal (A ⧸ P) (B ⧸ Q)]
    (lift : Function.Surjective (Ideal.Quotient.stabilizerHom Q P G))
    (u : ι → (k →ₐ[A ⧸ P] B ⧸ Q)) (v : k →ₐ[A ⧸ P] B ⧸ Q) :
    ∃ σ : ι → G, ∀ i, σ i • Q = Q ∧ ∀ x a,
      Ideal.Quotient.mk Q a = u i x → Ideal.Quotient.mk Q (σ i • a) = v x := by
  have step (i : ι) : ∃ g : G, g • Q = Q ∧ ∀ x a,
      Ideal.Quotient.mk Q a = u i x → Ideal.Quotient.mk Q (g • a) = v x := by
    obtain ⟨τ, hτ⟩ := residue_conjugate (u i) v
    obtain ⟨g, hg⟩ := lift τ
    refine ⟨g.val, g.property, ?_⟩
    intro x a ha
    change Ideal.Quotient.stabilizerHom Q P G g (Ideal.Quotient.mk Q a) = v x
    rw [hg, ha, hτ]
  choose σ hσ using step
  exact ⟨σ, hσ⟩

variable [Algebra.IsInvariant A B G]

/-- Independent corrections in a common finite Galois extension.
The prescribed marking v stays fixed throughout. -/
theorem align_residue_family [Finite G]
    (u : ι → (k →ₐ[A ⧸ P] B ⧸ Q)) (v : k →ₐ[A ⧸ P] B ⧸ Q) :
    ∃ σ : ι → G, ∀ i, σ i • Q = Q ∧ ∀ x a,
      Ideal.Quotient.mk Q a = u i x → Ideal.Quotient.mk Q (σ i • a) = v x :=
  by
    letI := Ideal.Quotient.normal G P Q
    exact align_with_stabilizer G P Q (Ideal.Quotient.stabilizerHom_surjective G P Q) u v

/-- The same construction on the full profinite group, with the ring
of integral algebraic elements given the discrete topology. -/
theorem align_residue_family_profinite [Normal (A ⧸ P) (B ⧸ Q)]
    [TopologicalSpace G] [CompactSpace G] [TotallyDisconnectedSpace G]
    [IsTopologicalGroup G] [TopologicalSpace B] [DiscreteTopology B] [ContinuousSMul G B]
    (u : ι → (k →ₐ[A ⧸ P] B ⧸ Q)) (v : k →ₐ[A ⧸ P] B ⧸ Q) :
    ∃ σ : ι → G, ∀ i, σ i • Q = Q ∧ ∀ x a,
      Ideal.Quotient.mk Q a = u i x → Ideal.Quotient.mk Q (σ i • a) = v x :=
  align_with_stabilizer G P Q
    (Ideal.Quotient.stabilizerHom_surjective_of_profinite (G := G) P Q) u v

end Q484.CrystalFull



