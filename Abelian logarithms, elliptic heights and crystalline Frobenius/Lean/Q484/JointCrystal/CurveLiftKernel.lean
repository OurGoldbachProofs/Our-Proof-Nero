import Q484.Division.Milne
import Q484.Upper.Tower

namespace Q484.JointCrystal
open NumberField Q484.Division Q484.Upper

variable {K L : Type} [Field K] [NumberField K] [Field L] [Algebra K L] [IsGalois K L]
  {G : Type} [AddCommGroup G] [DistribMulAction (L ≃ₐ[K] L) G]
  (M : IntermediateField K L) [NumberField M] [IsGalois K M] [FiniteDimensional K M]
  {N : ℕ} {S : Finset ℕ}

theorem curve_lift_kernel (Q : G) (fixed : ∀ g : L ≃ₐ[K] L, g • (N • Q) = N • Q)
    (sub : M.fixingSubgroup ≤ divStabilizer K L N Q)
    (good : ∀ D : IntermediateField K L, ∀ [NumberField D],
      D = IntermediateField.fixedField (markedStabilizer K L N Q) →
      unramifiedOutside K D (S ∪ N.primeFactors))
    (hN : 0 < N) (q : ℕ) (hq : q.Prime) (hS : q ∉ S ∪ N.primeFactors)
    (v : Ideal (𝓞 K)) (hv : v.IsMaximal) (hvq : v.LiesOver (Ideal.span {(q : ℤ)}))
    (w : Ideal (𝓞 M)) (hw : w.IsMaximal) (hwv : w.LiesOver v)
    (σ : M ≃ₐ[K] M) (hσ : ∀ x : 𝓞 M, σ • x - x ∈ w) :
    σ.liftNormal L ∈ divStabilizer K L N Q := by
  let H := markedStabilizer K L N Q
  let D := IntermediateField.fixedField H
  letI : H.Normal := markedStabilizer_normal fixed
  have incl : M.fixingSubgroup ≤ H := sub.trans divStabilizer_le_markedStabilizer
  obtain ⟨hfin,hn,hfix⟩ := fixedField_of_contains H M incl
  letI : FiniteDimensional K D := hfin
  letI : Normal K D := hn
  letI : NumberField D := towerNumberField K D
  letI : IsGalois K D := towerGalois K D
  have hDM : D ≤ M := by
    intro x hx
    rw [← InfiniteGalois.fixedField_fixingSubgroup M, IntermediateField.mem_fixedField_iff]
    exact fun g hg => (IntermediateField.mem_fixedField_iff H x).mp hx g (incl hg)
  have hm : σ.liftNormal L ∈ H := by
    rw [← hfix]
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).mpr
      (lift_fixes_unramified D M hDM _ (good D rfl) q hq hS v hv hvq w hw hwv σ hσ)
  have hf := mem_markedStabilizer.mp hm
  refine mem_divStabilizer.mpr ⟨?_,hf Q rfl,?_⟩
  · intro x hx
    have h := hf (x + Q) (by rw [smul_add,hx,zero_add])
    rw [smul_add,hf Q rfl] at h
    exact add_right_cancel h
  · intro z hz
    have hzM : z ∈ M := by
      rw [← InfiniteGalois.fixedField_fixingSubgroup M, IntermediateField.mem_fixedField_iff]
      exact fun g hg => (mem_divStabilizer.mp (sub hg)).2.2 z hz
    let u : M := ⟨z,hzM⟩
    have hu : u ^ N = 1 := by
      apply (algebraMap M L).injective
      rw [map_pow,map_one]
      exact hz
    have hnq : q ∉ N.primeFactors := fun h => hS (Finset.mem_union_right _ h)
    have hs := inertia_fix_nth_roots w (natCast_notMem_above hN hq hnq v hvq w hwv) σ hσ u hu
    change σ.liftNormal L (algebraMap M L u) = algebraMap M L u
    rw [AlgEquiv.liftNormal_commutes,hs]

end Q484.JointCrystal

