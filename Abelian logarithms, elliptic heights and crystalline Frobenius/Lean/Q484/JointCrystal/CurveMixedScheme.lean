import Q484.JointCrystal.CurveMixedLocalTorusFields
open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Division Q484.Geometry Q484.Readout Q484.Mixed

variable {K L I J : Type} [Field K] [NumberField K] [Field L] [Algebra K L]
  [IsGalois K L] [IsAlgClosed L] [CharZero L]

set_option maxHeartbeats 1800000 in
theorem curve_mixed_scheme_fields
    (G : Over (Spec (.of K))) [GrpObj G] [IsCommMonObj G]
    (R : schemePoints G (fieldSource K))
    (A B : AbelianVariety K)
    (projection : I → (G ⟶ A.variety)) [∀ i, IsMonHom (projection i)]
    (hgA : milneGoodModel A) (hgB : milneGoodModel B)
    (hetA : milneNormalization L A) (hetB : milneNormalization L B)
    (S : Finset ℕ) (hS : ∀ q ∈ S, Nat.Prime q)
    (inc : (J → Additive Lˣ) →+ fieldRows G L) (hinj : Function.Injective inc)
    (exactness : ∀ x, (∀ i, mapFieldPoints (projection i) x = 0) ↔ ∃ t, inc t = x)
    (frames : ∀ N : ℕ, 0 < N → ∀ Q : fieldRows G L,
      N • Q = restrictPoints G (fieldPointArrow K L) R →
      ∀ M : IntermediateField K L, ∀ [NumberField M] [IsGalois K M] [FiniteDimensional K M],
        M.fixingSubgroup = divStabilizer K L N Q ⊓
          divStabilizer K L N (0 : fieldRows B.variety L) ⊓
          divStabilizer K L N (0 : fieldRows A.variety L) →
        ∀ q : ℕ, q.Prime → q ∉ S → ∀ v : Ideal (𝓞 K), ∀ [v.IsMaximal],
          v.LiesOver (Ideal.span {(q : ℤ)}) → (N : 𝓞 K) ∉ v →
          ∀ (w : Ideal (𝓞 M)) [w.IsMaximal] [w.LiesOver v],
            ∃ f : fieldRows G L → J → M,
              (∀ x, N • x = N • Q → ∀ j, localPowerUnit w (f x j ^ N)) ∧
              (∀ (σ : M ≃ₐ[K] M) x, N • x = N • Q →
                (∀ i, mapFieldPoints (projection i) (σ.liftNormal L • x) = mapFieldPoints (projection i) x) →
                ∀ j, f (σ.liftNormal L • x) j = σ (f x j)) ∧
              (∀ y, N • y = N • Q → ∀ t, N • t = 0 → ∀ j,
                algebraMap M L (f (y + inc t) j : M) =
                  algebraMap M L (f y j : M) * ((t j).toMul : L))) :
    ∃ T : Finset ℕ, (∀ q ∈ T, Nat.Prime q) ∧
      ∀ (N : ℕ), 0 < N → ∀ Q : fieldRows G L,
        N • Q = restrictPoints G (fieldPointArrow K L) R →
        ∀ M : IntermediateField K L, ∀ [NumberField M] [IsGalois K M] [FiniteDimensional K M],
          M.fixingSubgroup = divStabilizer K L N Q ⊓
            divStabilizer K L N (0 : fieldRows B.variety L) ⊓
            divStabilizer K L N (0 : fieldRows A.variety L) →
          unramifiedOutside K M (T ∪ N.primeFactors) := by
  let P : I → A.points := fun i => Additive.ofMul (R.toMul ≫ projection i)
  exact curve_mixed_local_torus_fields G R A B
    (fun i => mapFieldPoints (L := L) (projection i))
    (fun i => mapFieldPoints_smul (projection i)) P
    (fun i => congrArg Additive.ofMul (Category.assoc (fieldPointArrow K L) R.toMul (projection i)))
    hgA hgB hetA hetB S hS inc hinj exactness frames

end Q484.JointCrystal

