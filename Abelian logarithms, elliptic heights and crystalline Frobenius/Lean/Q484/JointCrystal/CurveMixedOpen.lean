import Q484.JointCrystal.CurveFrameInclusion
import Q484.JointCrystal.CurveFrameSection
import Q484.JointCrystal.CurveMixedFibre
import Q484.JointCrystal.CurveChooseFrame
open CategoryTheory.Limits
open Q484.Height
open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Division Q484.Geometry Q484.Readout Q484.Mixed

variable {K L I : Type} [LinearOrder I] [Fintype I] [Field K] [NumberField K] [Field L] [Algebra K L]
  [IsGalois K L] [IsAlgClosed L] [CharZero L]

set_option maxHeartbeats 4000000 in
theorem curve_mixed_open_fields
    (G : Over (Spec (.of K))) [GrpObj G] [IsCommMonObj G]
    (R : schemePoints G (fieldSource K))
    (A B : AbelianVariety K)
    {C : PairIndex I → Over (Spec (.of K))}
    (p : ∀ j, C j ⟶ A.variety)
    (u : G ⟶ (∏ᶜ fun _ : I => A.variety)) (v : G ⟶ (∏ᶜ C))
    (sq : IsPullback u v (fibreBaseArrow I A.variety) (fibreTupleArrow p))
    [∀ j, GrpObj (C j)] [∀ j, IsCommMonObj (C j)]
    [∀ j, IsMonHom (p j)] [∀ k, IsMonHom (u ≫ Pi.π (fun _ : I => A.variety) k)]
    [∀ j, IsMonHom (v ≫ Pi.π C j)]
    {Y : Type} [AddCommGroup Y] (b : fieldRows A.variety L ≃+ Y)
    (incMap : ∀ j, Additive Lˣ →+ fieldRows (C j) L)
    (inj : ∀ j, Function.Injective (incMap j))
    (hex : ∀ j y, b (mapFieldPoints (L := L) (p j) y) = 0 ↔ ∃ z, incMap j z = y)
    (hgA : milneGoodModel A) (hgB : milneGoodModel B)
    (hetA : milneNormalization L A) (hetB : milneNormalization L B)
    (S : Finset ℕ) (hS : ∀ q ∈ S, Nat.Prime q)
    (frames :
      ∀ N : ℕ, 0 < N → ∀ Q : fieldRows G L,
      N • Q = restrictPoints G (fieldPointArrow K L) R →
      ∀ M : IntermediateField K L, ∀ [NumberField M] [IsGalois K M] [FiniteDimensional K M],
        M.fixingSubgroup = divStabilizer K L N Q ⊓
          divStabilizer K L N (0 : fieldRows B.variety L) ⊓
          divStabilizer K L N (0 : fieldRows A.variety L) →
        ∀ q : ℕ, q.Prime → q ∉ S → ∀ r : Ideal (𝓞 K), ∀ [r.IsMaximal],
          r.LiesOver (Ideal.span {(q : ℤ)}) → (N : 𝓞 K) ∉ r →
          ∀ (w : Ideal (𝓞 M)) [w.IsMaximal] [w.LiesOver r],
            ∀ j, let c := mapFieldPoints (L := L) (v ≫ Pi.π C j)
                 let base := mapFieldPoints (L := L) (p j)
                 let O := Localization.AtPrime w
                 ∃ (locMap : O →ₐ[𝓞 M] M) (D : Type) (chart : D → fieldRows (C j) L → L),
                   (∀ d (g : L ≃ₐ[K] L) y,
                     base (g • y) = base y → chart d (g • y) = g (chart d y)) ∧
                   (∀ a : fieldRows A.variety L, ∃ d : D,
                     ∀ x, N • x = N • Q → base (c x) = a →
                       (∃ (transition : O ≃ₗ[O] O) (mark : Oˣ),
                         algebraMap M L (locMap (transition 1)) * chart d (c x) ^ N =
                           algebraMap M L (locMap mark)) ∧
                       (∀ t : Additive Lˣ, N • t = 0 →
                         chart d (c x + incMap j t) = chart d (c x) * (t.toMul : L)))) :
    ∃ T : Finset ℕ, (∀ q ∈ T, Nat.Prime q) ∧
      ∀ (N : ℕ), 0 < N → ∀ Q : fieldRows G L,
        N • Q = restrictPoints G (fieldPointArrow K L) R →
        ∀ M : IntermediateField K L, ∀ [NumberField M] [IsGalois K M] [FiniteDimensional K M],
          M.fixingSubgroup = divStabilizer K L N Q ⊓
            divStabilizer K L N (0 : fieldRows B.variety L) ⊓
            divStabilizer K L N (0 : fieldRows A.variety L) →
          unramifiedOutside K M (T ∪ N.primeFactors) := by
  refine curve_mixed_read_fields G R A B p u v sq b incMap inj hex hgA hgB hetA hetB S hS ?_
  intro N hN Q hQ M hM gM dM hfix q hq hqS r hr hrq hNr w hw hwr j
  obtain ⟨locMap,D,chart,eqv,cover⟩ := frames N hN Q hQ M hfix q hq hqS r hrq hNr w j
  let c := mapFieldPoints (L := L) (v ≫ Pi.π C j)
  let base := mapFieldPoints (L := L) (p j)
  have vertical : ∀ t y, base (y + incMap j t) = base y := by
    intro t y
    have hk : base (incMap j t) = 0 := by
      apply b.injective
      rw [map_zero]
      exact (hex j _).mpr ⟨t,rfl⟩
    rw [map_add, hk, add_zero]
  let Z : Set (fieldRows (C j) L) := {y | ∃ x, N • x = N • Q ∧ c x = y}
  have hcover := curve_choose_frame M w locMap N base (incMap j) vertical Z chart eqv
  have hread := hcover (by
    intro a
    obtain ⟨d,hd⟩ := cover a
    refine ⟨d,?_⟩
    rintro y ⟨x,hx,rfl⟩ hy
    exact hd x hx hy)
  obtain ⟨read,he,hu,ht⟩ := hread
  exact ⟨read,he,fun x hx => hu (c x) ⟨x,hx,rfl⟩,
    fun x hx => ht (c x) ⟨x,hx,rfl⟩⟩

set_option maxHeartbeats 4000000 in
theorem curve_mixed_section_fields
    (G : Over (Spec (.of K))) [GrpObj G] [IsCommMonObj G]
    (R : schemePoints G (fieldSource K))
    (A B : AbelianVariety K)
    {C : PairIndex I → Over (Spec (.of K))}
    (p : ∀ j, C j ⟶ A.variety)
    (u : G ⟶ (∏ᶜ fun _ : I => A.variety)) (v : G ⟶ (∏ᶜ C))
    (sq : IsPullback u v (fibreBaseArrow I A.variety) (fibreTupleArrow p))
    [∀ j, GrpObj (C j)] [∀ j, IsCommMonObj (C j)]
    [∀ j, IsMonHom (p j)] [∀ k, IsMonHom (u ≫ Pi.π (fun _ : I => A.variety) k)]
    [∀ j, IsMonHom (v ≫ Pi.π C j)]
    {Y : Type} [AddCommGroup Y] (b : fieldRows A.variety L ≃+ Y)
    (incMap : ∀ j, Additive Lˣ →+ fieldRows (C j) L)
    (inj : ∀ j, Function.Injective (incMap j))
    (hex : ∀ j y, b (mapFieldPoints (L := L) (p j) y) = 0 ↔ ∃ z, incMap j z = y)
    (hgA : milneGoodModel A) (hgB : milneGoodModel B)
    (hetA : milneNormalization L A) (hetB : milneNormalization L B)
    (S : Finset ℕ) (hS : ∀ q ∈ S, Nat.Prime q)
    (frames :
      ∀ N : ℕ, 0 < N → ∀ Q : fieldRows G L,
      N • Q = restrictPoints G (fieldPointArrow K L) R →
      ∀ M : IntermediateField K L, ∀ [NumberField M] [IsGalois K M] [FiniteDimensional K M],
        M.fixingSubgroup = divStabilizer K L N Q ⊓
          divStabilizer K L N (0 : fieldRows B.variety L) ⊓
          divStabilizer K L N (0 : fieldRows A.variety L) →
        ∀ q : ℕ, q.Prime → q ∉ S → ∀ r : Ideal (𝓞 K), ∀ [r.IsMaximal],
          r.LiesOver (Ideal.span {(q : ℤ)}) → (N : 𝓞 K) ∉ r →
          ∀ (w : Ideal (𝓞 M)) [w.IsMaximal] [w.LiesOver r],
            ∀ j, let c := mapFieldPoints (L := L) (v ≫ Pi.π C j)
                 let base := mapFieldPoints (L := L) (p j)
                 let O := Localization.AtPrime w
                 let locMap := curveFrameInclusion w
                 ∀ a : fieldRows A.variety L,
                   ∃ (U : (C j).left.Opens) (s : Γ((C j).left,U)),
                     ∀ x, N • x = N • Q → base (c x) = a →
                       (∃ (transition : O ≃ₗ[O] O) (mark : Oˣ),
                         algebraMap M L (locMap (transition 1)) * curveFrameSection U s (c x) ^ N =
                           algebraMap M L (locMap mark)) ∧
                       (∀ t : Additive Lˣ, N • t = 0 →
                         curveFrameSection U s (c x + incMap j t) =
                           curveFrameSection U s (c x) * (t.toMul : L))) :
    ∃ T : Finset ℕ, (∀ q ∈ T, Nat.Prime q) ∧
      ∀ (N : ℕ), 0 < N → ∀ Q : fieldRows G L,
        N • Q = restrictPoints G (fieldPointArrow K L) R →
        ∀ M : IntermediateField K L, ∀ [NumberField M] [IsGalois K M] [FiniteDimensional K M],
          M.fixingSubgroup = divStabilizer K L N Q ⊓
            divStabilizer K L N (0 : fieldRows B.variety L) ⊓
            divStabilizer K L N (0 : fieldRows A.variety L) →
          unramifiedOutside K M (T ∪ N.primeFactors) := by
  refine curve_mixed_open_fields G R A B p u v sq b incMap inj hex hgA hgB hetA hetB S hS ?_
  intro N hN Q hQ M hM gM dM hfix q hq hqS r hr hrq hNr w hw hwr j
  have cover := frames N hN Q hQ M hfix q hq hqS r hrq hNr w j
  choose U s hs using cover
  refine ⟨curveFrameInclusion w,fieldRows A.variety L,fun a => curveFrameSection (U a) (s a),?_,?_⟩
  · intro a g y _
    exact curveFrameSection_smul (U a) (s a) g y
  · intro a
    exact ⟨a,hs a⟩

end Q484.JointCrystal
