import Q484.JointCrystal.CurveChartDifference
import Q484.JointCrystal.CurveIntegralChartGroup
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
theorem curve_mixed_coordinates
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
    (U₀ : (Spec (.of (𝓞 K))).Opens) (model : GoodModel A U₀) (hgB : milneGoodModel B)
    (hetA : milneNormalization L A) (hetB : milneNormalization L B)
    (exc : Finset ℕ) (hexc : ∀ q ∈ exc, Nat.Prime q)
    (frames :
      ∀ M : IntermediateField K L, ∀ [NumberField M] [IsGalois K M] [FiniteDimensional K M],
        ∀ q : ℕ, q.Prime → q ∉ exc → ∀ r : Ideal (𝓞 K), ∀ [r.IsMaximal],
          r.LiesOver (Ideal.span {(q : ℤ)}) →
          (⟨r,inferInstance⟩ : PrimeSpectrum (𝓞 K)) ∈ basePrimes U₀ →
          ∀ (w : Ideal (𝓞 M)) [w.IsMaximal] [w.LiesOver r],
            ∀ j, let c := mapFieldPoints (L := L) (v ≫ Pi.π C j)
                 let base := mapFieldPoints (L := L) (p j)
                 let O := Localization.AtPrime w
                 let locMap := curveFrameInclusion w
                 let f := (algebraMap M L).comp locMap.toRingHom
                 ∃ (lift : fieldRows A.variety M → fieldRows (C j) L)
                   (U : fieldRows A.variety M → (C j).left.Opens)
                   (s : ∀ a, Γ((C j).left,U a)),
                   (∀ a, base (lift a) = towerPoints K M L A.variety a) ∧
                   (∀ a t, curveFrameSection (U a) (s a) (lift a + incMap j t) = (t.toMul : L)) ∧
                   (∀ a b, ∃ u : Oˣ, curveFrameSection (U (a+b)) (s (a+b)) (lift a + lift b) = f u) ∧
                   ∃ a, let m := c (restrictPoints G (fieldPointArrow K L) R)
                        base m = towerPoints K M L A.variety a ∧
                        ∃ u : Oˣ, curveFrameSection (U a) (s a) m = f u) :
    ∃ T : Finset ℕ, (∀ q ∈ T, Nat.Prime q) ∧
      ∀ (N : ℕ), 0 < N → ∀ Q : fieldRows G L,
        N • Q = restrictPoints G (fieldPointArrow K L) R →
        ∀ M : IntermediateField K L, ∀ [NumberField M] [IsGalois K M] [FiniteDimensional K M],
          M.fixingSubgroup = divStabilizer K L N Q ⊓
            divStabilizer K L N (0 : fieldRows B.variety L) ⊓
            divStabilizer K L N (0 : fieldRows A.variety L) →
          unramifiedOutside K M (T ∪ N.primeFactors) := by
  refine curve_mixed_chart_fields G R A B p u v sq b incMap inj hex U₀ model hgB hetA hetB exc hexc ?_
  intro M hM gM dM q hq hn r hr hrq hrU w hw hwr j c base O locMap torus
  let f := (algebraMap M L).comp locMap.toRingHom
  have ex : ∀ y, base y = 0 → ∃ t, incMap j t = y := by
    intro y hy
    apply (hex j y).mp
    change b (base y) = 0
    rw [hy,map_zero]
  obtain ⟨lift,U,s,proj,coord,law,⟨a₀,mark⟩⟩ := frames M q hq hn r hrq hrU w j
  refine ⟨lift,proj,?_,?_,fun a => ⟨U a,s a,coord a⟩⟩
  · intro a b
    exact curve_chart_unit_difference base (incMap j) f ex (lift (a+b)) (lift a + lift b)
      (by rw [map_add,proj,proj,proj,map_add]) _ (coord (a+b)) (law a b)
  · refine ⟨a₀,?_⟩
    exact curve_chart_unit_difference base (incMap j) f ex (lift a₀) _
      (mark.1.trans (proj a₀).symm) _ (coord a₀) mark.2

end Q484.JointCrystal

