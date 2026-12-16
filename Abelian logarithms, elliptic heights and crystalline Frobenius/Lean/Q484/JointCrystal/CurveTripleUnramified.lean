import Q484.JointCrystal.CurveLiftKernel

namespace Q484.JointCrystal
open Q484.Division

variable {K L : Type} [Field K] [NumberField K] [Field L] [Algebra K L] [IsGalois K L]
  {G A B : Type} [AddCommGroup G] [AddCommGroup A] [AddCommGroup B]
  [DistribMulAction (L ≃ₐ[K] L) G] [DistribMulAction (L ≃ₐ[K] L) A]
  [DistribMulAction (L ≃ₐ[K] L) B]
  (M : IntermediateField K L) [NumberField M] [IsGalois K M] [FiniteDimensional K M]
  {N : ℕ} {S : Finset ℕ}

theorem curve_triple_unramified (Q : G)
    (fixed : ∀ g : L ≃ₐ[K] L, g • (N • Q) = N • Q)
    (ker : M.fixingSubgroup = divStabilizer K L N Q ⊓
      divStabilizer K L N (0 : A) ⊓ divStabilizer K L N (0 : B))
    (hN : 0 < N)
    (mixed : ∀ D : IntermediateField K L, ∀ [NumberField D],
      D = IntermediateField.fixedField (markedStabilizer K L N Q) →
      unramifiedOutside K D (S ∪ N.primeFactors))
    (first : ∀ D : IntermediateField K L, ∀ [NumberField D],
      D = IntermediateField.fixedField (markedStabilizer K L N (0 : A)) →
      unramifiedOutside K D (S ∪ N.primeFactors))
    (second : ∀ D : IntermediateField K L, ∀ [NumberField D],
      D = IntermediateField.fixedField (markedStabilizer K L N (0 : B)) →
      unramifiedOutside K D (S ∪ N.primeFactors)) :
    unramifiedOutside K M (S ∪ N.primeFactors) := by
  apply unramifiedOutside_of_inertia
  intro q hq hs v hv hvq w hw hwv σ hσ y
  have hfix : σ.liftNormal L ∈ M.fixingSubgroup := by
    rw [ker]
    exact ⟨⟨curve_lift_kernel M Q fixed (by rw [ker]; exact le_trans inf_le_left inf_le_left)
        mixed hN q hq hs v hv hvq w hw hwv σ hσ,
      curve_lift_kernel M (0 : A) (fun _ => by simp)
        (by rw [ker]; exact le_trans inf_le_left inf_le_right)
        first hN q hq hs v hv hvq w hw hwv σ hσ⟩,
      curve_lift_kernel M (0 : B) (fun _ => by simp) (by rw [ker]; exact inf_le_right)
        second hN q hq hs v hv hvq w hw hwv σ hσ⟩
  apply (algebraMap M L).injective
  rw [← AlgEquiv.liftNormal_commutes]
  exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp hfix _ y.property

end Q484.JointCrystal
