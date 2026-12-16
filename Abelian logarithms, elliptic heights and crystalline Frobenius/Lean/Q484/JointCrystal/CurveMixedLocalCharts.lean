import Q484.JointCrystal.CurveNormalizedFields
import Q484.JointCrystal.CurveMixedRadical

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Division Q484.Geometry Q484.Readout Q484.Mixed

variable {K L I : Type} [Field K] [NumberField K] [Field L] [Algebra K L]
  [IsGalois K L] [IsAlgClosed L] [CharZero L]

/-- Local coordinates on the toric fibres after fixing the projected marked fibres.
A coordinate is allowed to depend on the place. -/
def curveMixedLocalCharts (M : IntermediateField K L) [NumberField M]
    (w : Ideal (𝓞 M)) (N : ℕ) (H : Subgroup (L ≃ₐ[K] L)) : Prop :=
  ∃ U : Set M, (∀ z ∈ U, localPowerUnit w (z ^ N)) ∧
    (∀ σ : M ≃ₐ[K] M, σ.liftNormal L ∈ H → ∀ z ∈ U, (σ z) ^ N = z ^ N) ∧
    (∀ σ : M ≃ₐ[K] M, σ.liftNormal L ∈ H → (∀ z ∈ U, σ z = z) → ∀ y : M, σ y = y)

set_option maxHeartbeats 1800000 in
theorem curve_mixed_local_fields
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
    (charts : ∀ N : ℕ, 0 < N → ∀ Q : fieldRows G L,
      N • Q = restrictPoints G (fieldPointArrow K L) R →
      ∀ M : IntermediateField K L, ∀ [NumberField M] [IsGalois K M] [FiniteDimensional K M],
        M.fixingSubgroup = divStabilizer K L N Q ⊓
          divStabilizer K L N (0 : fieldRows B.variety L) ⊓
          divStabilizer K L N (0 : fieldRows A.variety L) →
        ∀ q : ℕ, q.Prime → q ∉ S → ∀ v : Ideal (𝓞 K), ∀ [v.IsMaximal],
          v.LiesOver (Ideal.span {(q : ℤ)}) → (N : 𝓞 K) ∉ v →
          ∀ (w : Ideal (𝓞 M)) [w.IsMaximal] [w.LiesOver v],
            curveMixedLocalCharts M w N ((⨅ i, divStabilizer K L N (π i Q)) ⊓
              (divStabilizer K L N (0 : fieldRows B.variety L) ⊓
              divStabilizer K L N (0 : fieldRows A.variety L)))) :
    ∃ T : Finset ℕ, (∀ q ∈ T, Nat.Prime q) ∧
      ∀ (N : ℕ), 0 < N → ∀ Q : fieldRows G L,
        N • Q = restrictPoints G (fieldPointArrow K L) R →
        ∀ M : IntermediateField K L, ∀ [NumberField M] [IsGalois K M] [FiniteDimensional K M],
          M.fixingSubgroup = divStabilizer K L N Q ⊓
            divStabilizer K L N (0 : fieldRows B.variety L) ⊓
            divStabilizer K L N (0 : fieldRows A.variety L) →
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
  apply unramifiedOutside_of_inertia
  intro q hq hx v hv hvq w hw hwv σ hσ
  have hn : q ∉ N.primeFactors := fun h => hx (Finset.mem_union_right _ h)
  have hs : q ∉ S := fun h => hx (by simp [h])
  obtain ⟨U,hu,powers,separates⟩ := charts N hN Q hQ M hM q hq hs v hvq
    (prime_to_level hN hq hn v hvq) w
  have hA : M.fixingSubgroup ≤ divStabilizer K L N (0 : fieldRows A.variety L) := by
    rw [hM]; exact inf_le_right
  have hB : M.fixingSubgroup ≤ divStabilizer K L N (0 : fieldRows B.variety L) := by
    rw [hM]; exact le_trans inf_le_left inf_le_right
  have first := curve_lift_kernel M (0 : fieldRows A.variety L) (fun _ => by simp) hA
    (ha 0 N hN 0 (by rw [smul_zero,map_zero])) hN q hq
    (show q ∉ SA ∪ N.primeFactors from fun h => hx (by simp only [Finset.mem_union] at h ⊢; tauto))
    v hv hvq w hw hwv σ hσ
  have second := curve_lift_kernel M (0 : fieldRows B.variety L) (fun _ => by simp) hB
    (hb 0 N hN 0 (by rw [smul_zero,map_zero])) hN q hq
    (show q ∉ SB ∪ N.primeFactors from fun h => hx (by simp only [Finset.mem_union] at h ⊢; tauto))
    v hv hvq w hw hwv σ hσ
  have proj : σ.liftNormal L ∈ ⨅ i, divStabilizer K L N (π i Q) := by
    apply Subgroup.mem_iInf.mpr
    intro i
    have sub : M.fixingSubgroup ≤ divStabilizer K L N (π i Q) := by
      intro g hg
      obtain ⟨ht,_,hr⟩ := mem_divStabilizer.mp (hA hg)
      have hg' : g ∈ divStabilizer K L N Q := by rw [hM] at hg; exact hg.1.1
      exact mem_divStabilizer.mpr ⟨ht,by rw [← comm, (mem_divStabilizer.mp hg').2.1],hr⟩
    have fixed (g : L ≃ₐ[K] L) : g • (N • π i Q) = N • π i Q := by
      rw [← map_nsmul,hQ,← comm,smul_extendPoints]
    exact curve_lift_kernel M (π i Q) fixed sub
      (ha (P i) N hN (π i Q) (by rw [← map_nsmul,hQ]; exact base i)) hN q hq
      (show q ∉ SA ∪ N.primeFactors from fun h => hx (by simp only [Finset.mem_union] at h ⊢; tauto))
      v hv hvq w hw hwv σ hσ
  apply separates σ ⟨proj,second,first⟩
  intro z hz
  exact inertia_local_radical w σ hσ z N hN (natCast_notMem_above hN hq hn v hvq w hwv)
    (hu z hz) (powers σ ⟨proj,second,first⟩ z hz)

end Q484.JointCrystal

