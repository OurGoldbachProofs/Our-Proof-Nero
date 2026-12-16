import Q484.JointCrystal.CurveMixedLift
import Q484.JointCrystal.CurveIntegralFrame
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
theorem curve_mixed_integral_fields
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
                   ∃ (D E : Type) (dD : AddCommGroup D) (dE : AddCommGroup E),
                     letI := dD
                     letI := dE
                     ∃ (ip : D →+ E) (it : Additive Oˣ →+ D)
                     (gen : D →+ fieldRows (C j) L) (sp : E →+ fieldRows A.variety L)
                     (e m : D) (U : (C j).left.Opens) (s : Γ((C j).left,U)),
                     (∀ x, ip x = 0 → ∃ t, it t = x) ∧ Function.Injective sp ∧
                     (∀ x, sp (ip x) = base (gen x)) ∧
                     (∀ t, gen (it t) = incMap j (Additive.ofMul (Units.map
                       ((algebraMap M L).comp locMap.toRingHom).toMonoidHom t.toMul))) ∧
                     base (gen e) = a ∧ gen m = c (restrictPoints G (fieldPointArrow K L) R) ∧
                     (∀ t, curveFrameSection U s (gen e + incMap j t) = (t.toMul : L))) :
    ∃ T : Finset ℕ, (∀ q ∈ T, Nat.Prime q) ∧
      ∀ (N : ℕ), 0 < N → ∀ Q : fieldRows G L,
        N • Q = restrictPoints G (fieldPointArrow K L) R →
        ∀ M : IntermediateField K L, ∀ [NumberField M] [IsGalois K M] [FiniteDimensional K M],
          M.fixingSubgroup = divStabilizer K L N Q ⊓
            divStabilizer K L N (0 : fieldRows B.variety L) ⊓
            divStabilizer K L N (0 : fieldRows A.variety L) →
          unramifiedOutside K M (T ∪ N.primeFactors) := by
  refine curve_mixed_lift_fields G R A B p u v sq b incMap inj hex hgA hgB hetA hetB S hS ?_
  intro N hN Q hQ M hM gM dM hfix q hq hqS r hr hrq hNr w hw hwr j c base O locMap a ha
  obtain ⟨D,E,dD,dE,ip,it,gen,sp,e,m,U,s,ex,sep,comm,torus,he,hm,read⟩ :=
    frames N hN Q hQ M hfix q hq hqS r hrq hNr w j a ha
  letI : AddCommGroup D := dD
  letI : AddCommGroup E := dE
  obtain ⟨x,hx,hbase⟩ := ha
  have hp : N • base (gen e) = base (gen m) := by
    rw [he,← hbase,← map_nsmul,← map_nsmul,hx,hQ,hm]
  obtain ⟨z,mark,power,ratio⟩ := curve_integral_frame_ratio locMap.toRingHom N
    base (incMap j) ip it ex gen sp sep comm torus e m hp
  exact ⟨gen e,U,s,LinearEquiv.refl O O,mark,z,he,read,ratio,hm.symm.trans power⟩

end Q484.JointCrystal


