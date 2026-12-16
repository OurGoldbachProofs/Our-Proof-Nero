import Q484.JointCrystal.CurveMixedOpen
import Q484.JointCrystal.CurveFrameLift
open CategoryTheory.Limits
open Q484.Height
open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Division Q484.Geometry Q484.Readout Q484.Mixed

variable {K L I : Type} [LinearOrder I] [Fintype I] [Field K] [NumberField K] [Field L] [Algebra K L]
  [IsGalois K L] [IsAlgClosed L] [CharZero L]

set_option maxHeartbeats 4000000 in
theorem curve_mixed_lift_fields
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
                   (∃ x, N • x = N • Q ∧ base (c x) = a) →
                   ∃ (e : fieldRows (C j) L) (U : (C j).left.Opens) (s : Γ((C j).left,U))
                     (transition : O ≃ₗ[O] O) (mark : Oˣ) (z : Additive Lˣ),
                     base e = a ∧
                     (∀ t, curveFrameSection U s (e + incMap j t) = (t.toMul : L)) ∧
                     algebraMap M L (locMap (transition 1)) * (z.toMul : L) = algebraMap M L (locMap mark) ∧
                     c (restrictPoints G (fieldPointArrow K L) R) = N • e + incMap j z) :
    ∃ T : Finset ℕ, (∀ q ∈ T, Nat.Prime q) ∧
      ∀ (N : ℕ), 0 < N → ∀ Q : fieldRows G L,
        N • Q = restrictPoints G (fieldPointArrow K L) R →
        ∀ M : IntermediateField K L, ∀ [NumberField M] [IsGalois K M] [FiniteDimensional K M],
          M.fixingSubgroup = divStabilizer K L N Q ⊓
            divStabilizer K L N (0 : fieldRows B.variety L) ⊓
            divStabilizer K L N (0 : fieldRows A.variety L) →
          unramifiedOutside K M (T ∪ N.primeFactors) := by
  refine curve_mixed_section_fields G R A B p u v sq b incMap inj hex hgA hgB hetA hetB S hS ?_
  intro N hN Q hQ M hM gM dM hfix q hq hqS r hr hrq hNr w hw hwr j
  let c := mapFieldPoints (L := L) (v ≫ Pi.π C j)
  let base := mapFieldPoints (L := L) (p j)
  have exactness : ∀ y, base y = 0 ↔ ∃ z, incMap j z = y := by
    intro y
    rw [← hex j y]
    exact (map_eq_zero_iff b b.injective).symm
  intro c₁ base₁ O₁ locMap₁ a
  by_cases ha : ∃ x, N • x = N • Q ∧ base (c x) = a
  · obtain ⟨e,U,s,transition,mark,z,he,frame,ratio,power⟩ :=
      frames N hN Q hQ M hfix q hq hqS r hrq hNr w j a ha
    refine ⟨U,s,?_⟩
    intro x hx hbase
    have hp : N • c x = N • e + incMap j z := by
      rw [← map_nsmul, hx, hQ]
      exact power
    obtain ⟨hl,ht⟩ := curve_frame_from_lift (curveFrameInclusion w).toRingHom N base
      (incMap j) (inj j) exactness e (curveFrameSection U s) frame transition mark z ratio
      (c x) (hbase.trans he.symm) hp
    exact ⟨⟨transition,mark,hl⟩,fun t _ => ht t⟩
  · refine ⟨⊤,0,?_⟩
    intro x hx hbase
    exact (ha ⟨x,hx,hbase⟩).elim

end Q484.JointCrystal
