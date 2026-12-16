import Q484.CrystalFull.ResidueFamily

namespace Q484.CrystalFull
open scoped Pointwise
attribute [local instance] Ideal.Quotient.field
set_option backward.isDefEq.respectTransparency false

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (G : Type*) [Group G] [MulSemiringAction G B] [SMulCommClass G A B]
    [Algebra.IsInvariant A B G]
    (P : Ideal A) (Q : Ideal B) [P.IsMaximal] [Q.IsMaximal] [Q.LiesOver P]
    {ι k : Type*} [Field k] [Algebra (A ⧸ P) k]

/-- Recover the full residue automorphism from the chosen decomposition
group element, so commutation also holds on coefficients outside k. -/
theorem residue_actions_of_stabilizer
    (u : ι → (k →ₐ[A ⧸ P] B ⧸ Q)) (v : k →ₐ[A ⧸ P] B ⧸ Q)
    (τ : ι → G) (h : ∀ i, τ i • Q = Q ∧ ∀ x a,
      Ideal.Quotient.mk Q a = u i x → Ideal.Quotient.mk Q (τ i • a) = v x) :
    ∃ (σ : ι → (B ≃+* B)) (ρ : ι → ((B ⧸ Q) ≃+* (B ⧸ Q))), ∀ i,
      (∀ a, σ i a = τ i • a) ∧
      (ρ i).toRingHom.comp (u i).toRingHom = v.toRingHom ∧
      (Ideal.Quotient.mk Q).comp (σ i).toRingHom =
        (ρ i).toRingHom.comp (Ideal.Quotient.mk Q) := by
  let t (i : ι) : MulAction.stabilizer G Q := ⟨τ i,(h i).1⟩
  let σ (i : ι) := (MulSemiringAction.toAlgEquiv A B (τ i)).toRingEquiv
  let ρ (i : ι) := (Ideal.Quotient.stabilizerHom Q P G (t i)).toRingEquiv
  refine ⟨σ,ρ,fun i => ⟨fun _ => rfl,?_,?_⟩⟩
  · apply RingHom.ext
    intro x
    change ρ i (u i x) = v x
    obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective (u i x)
    rw [← ha]
    exact (h i).2 x a ha
  · apply RingHom.ext
    intro a
    rfl

/-- Simultaneous corrections on the common fraction field, its integral
subring and its residue field. Both squares commute as ring homomorphisms. -/
theorem align_residue_automorphisms_profinite (K : Type*) [Field K]
    [Algebra B K] [IsFractionRing B K] [Normal (A ⧸ P) (B ⧸ Q)]
    [TopologicalSpace G] [CompactSpace G] [TotallyDisconnectedSpace G]
    [IsTopologicalGroup G] [TopologicalSpace B] [DiscreteTopology B] [ContinuousSMul G B]
    (u : ι → (k →ₐ[A ⧸ P] B ⧸ Q)) (v : k →ₐ[A ⧸ P] B ⧸ Q) :
    ∃ (τ : ι → G) (g : ι → (K ≃+* K)) (σ : ι → (B ≃+* B))
      (ρ : ι → ((B ⧸ Q) ≃+* (B ⧸ Q))), ∀ i,
      τ i • Q = Q ∧ (∀ a, σ i a = τ i • a) ∧
      (ρ i).toRingHom.comp (u i).toRingHom = v.toRingHom ∧
      (Ideal.Quotient.mk Q).comp (σ i).toRingHom =
        (ρ i).toRingHom.comp (Ideal.Quotient.mk Q) ∧
      (algebraMap B K).comp (σ i).toRingHom = (g i).toRingHom.comp (algebraMap B K) := by
  obtain ⟨τ,h⟩ := align_residue_family_profinite G P Q u v
  obtain ⟨σ,ρ,hσ⟩ := residue_actions_of_stabilizer G P Q u v τ h
  refine ⟨τ,fun i => IsFractionRing.ringEquivOfRingEquiv (σ i),σ,ρ,fun i =>
    ⟨(h i).1,(hσ i).1,(hσ i).2.1,(hσ i).2.2,?_⟩⟩
  apply RingHom.ext
  intro a
  exact (IsFractionRing.ringEquivOfRingEquiv_algebraMap (K := K) (L := K) (σ i) a).symm

end Q484.CrystalFull
