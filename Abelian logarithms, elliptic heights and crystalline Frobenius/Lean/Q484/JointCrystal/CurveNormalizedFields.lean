import Q484.JointCrystal.CurveTripleUnramified
import Q484.Division.Normalization

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Division Q484.Geometry Q484.Readout

variable {K L : Type} [Field K] [NumberField K] [Field L] [Algebra K L]
  [IsGalois K L] [IsAlgClosed L] [CharZero L]

theorem curve_normalized_fields
    (G : Over (Spec (.of K))) [GrpObj G] [IsCommMonObj G]
    (R : schemePoints G (fieldSource K))
    (A B : AbelianVariety K)
    (hgA : milneGoodModel A) (hgB : milneGoodModel B)
    (hetA : milneNormalization L A) (hetB : milneNormalization L B)
    (S : Finset ℕ) (hS : ∀ q ∈ S, Nat.Prime q)
    (het : ∀ n : ℕ, 0 < n → ∀ D : IntermediateField K L, ∀ [NumberField D],
      D = IntermediateField.adjoin K
        (fiberCoordinates G n (restrictPoints G (fieldPointArrow K L) R)) →
      ∀ q : ℕ, q.Prime → q ∉ S → ∀ v : Ideal (𝓞 K), ∀ [v.IsMaximal],
        v.LiesOver (Ideal.span {(q : ℤ)}) → (n : 𝓞 K) ∉ v →
        ∀ (w : Ideal (𝓞 D)) [w.IsMaximal] [w.LiesOver v],
          let := Localization.AtPrime.algebraOfLiesOver v w
          Algebra.FormallyEtale (Localization.AtPrime v) (Localization.AtPrime w)) :
    ∃ T : Finset ℕ, (∀ q ∈ T, Nat.Prime q) ∧
      ∀ (N : ℕ), 0 < N → ∀ Q : fieldRows G L,
        N • Q = restrictPoints G (fieldPointArrow K L) R →
        ∀ M : IntermediateField K L, ∀ [NumberField M] [IsGalois K M] [FiniteDimensional K M],
          M.fixingSubgroup = divStabilizer K L N Q ⊓
            divStabilizer K L N (0 : fieldRows A.variety L) ⊓
            divStabilizer K L N (0 : fieldRows B.variety L) →
          unramifiedOutside K M (T ∪ N.primeFactors) := by
  obtain ⟨SA,hSA,ha⟩ := milneMarkedField_of_normalization L A hgA hetA
  obtain ⟨SB,hSB,hb⟩ := milneMarkedField_of_normalization L B hgB hetB
  refine ⟨S ∪ SA ∪ SB,?_,?_⟩
  · intro q hq
    simp only [Finset.mem_union] at hq
    rcases hq with (h | h) | h
    · exact hS q h
    · exact hSA q h
    · exact hSB q h
  intro N hN Q hQ M _ _ _ hM
  have fixed (g : L ≃ₐ[K] L) : g • (N • Q) = N • Q := by
    rw [hQ]
    exact smul_extendPoints g R
  apply curve_triple_unramified M Q fixed hM hN
  · intro D _ hD q hq hx v hv hvq w hw hwv
    have he : D = IntermediateField.adjoin K
        (fiberCoordinates G N (restrictPoints G (fieldPointArrow K L) R)) := by
      rw [hD,markedField_eq_adjoin,hQ]
    have hn : q ∉ N.primeFactors := fun h => hx (Finset.mem_union_right _ h)
    have hs : q ∉ S := fun h => hx (by simp [h])
    exact ramificationIdx_one_of_formallyEtale v w
      (het N hN D he q hq hs v hvq (prime_to_level hN hq hn v hvq) w)
  · intro D _ hD q hq hx
    apply ha 0 N hN 0 (by rw [smul_zero,map_zero]) D hD q hq
    exact fun h => hx (by simp only [Finset.mem_union] at h ⊢; tauto)
  · intro D _ hD q hq hx
    apply hb 0 N hN 0 (by rw [smul_zero,map_zero]) D hD q hq
    exact fun h => hx (by simp only [Finset.mem_union] at h ⊢; tauto)

end Q484.JointCrystal
