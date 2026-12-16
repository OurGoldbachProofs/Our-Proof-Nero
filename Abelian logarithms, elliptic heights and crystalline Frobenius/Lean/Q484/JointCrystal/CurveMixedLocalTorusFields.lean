import Q484.JointCrystal.CurveMixedLocalTorus
import Q484.JointCrystal.CurveMixedRadical

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Division Q484.Geometry Q484.Readout Q484.Mixed

variable {K L I J : Type} [Field K] [NumberField K] [Field L] [Algebra K L]
  [IsGalois K L] [IsAlgClosed L] [CharZero L]

set_option maxHeartbeats 1800000 in
theorem curve_mixed_local_torus_fields
    (G : Over (Spec (.of K))) [GrpObj G] [IsCommMonObj G]
    (R : schemePoints G (fieldSource K))
    (A B : AbelianVariety K)
    (π : I → fieldRows G L →+ fieldRows A.variety L)
    (comm : ∀ i (g : L ≃ₐ[K] L) x, π i (g • x) = g • π i x)
    (P : I → A.points)
    (base : ∀ i, π i (restrictPoints G (fieldPointArrow K L) R) = A.extend L (P i))
    (hgA : milneGoodModel A) (hgB : milneGoodModel B)
    (hetA : milneNormalization L A) (hetB : milneNormalization L B)
    (S : Finset ℕ) (hS : ∀ q ∈ S, Nat.Prime q)
    (inc : (J → Additive Lˣ) →+ fieldRows G L) (hinj : Function.Injective inc)
    (exactness : ∀ x, (∀ i, π i x = 0) ↔ ∃ t, inc t = x)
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
                (∀ i, π i (σ.liftNormal L • x) = π i x) →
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
  apply curve_mixed_local_fields G R A B π comm P base hgA hgB hetA hetB S hS
  intro N hN Q hQ M _ _ _ hM q hq hs v hv hvq hn w hw hwv
  obtain ⟨f,unit,action,translate⟩ := frames N hN Q hQ M hM q hq hs v hvq hn w
  have fixed (g : L ≃ₐ[K] L) : g • (N • Q) = N • Q := by
    rw [hQ]
    exact smul_extendPoints g R
  exact curveMixedLocalCharts_of_torus M w N hN Q π comm fixed
    (divStabilizer K L N (0 : fieldRows B.variety L) ⊓
      divStabilizer K L N (0 : fieldRows A.variety L))
    (by rw [hM,inf_assoc]) (fun g hg => (mem_divStabilizer.mp hg.1).2.2)
    f unit action inc hinj exactness translate

end Q484.JointCrystal

