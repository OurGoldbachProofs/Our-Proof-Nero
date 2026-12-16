import Q484.JointCrystal.CurveMixedGood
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

noncomputable def curveUnitsHom {O : Type} [CommRing O] (f : O →+* L) :
    Additive Oˣ →+ Additive Lˣ where
  toFun t := Additive.ofMul (Units.map f.toMonoidHom t.toMul)
  map_zero' := congrArg Additive.ofMul (map_one (Units.map f.toMonoidHom))
  map_add' t u := congrArg Additive.ofMul (map_mul (Units.map f.toMonoidHom) t.toMul u.toMul)

set_option maxHeartbeats 4000000 in
theorem curve_mixed_chart_fields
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
                 let torus := (incMap j).comp (curveUnitsHom ((algebraMap M L).comp locMap.toRingHom))
                 ∃ lift : fieldRows A.variety M → fieldRows (C j) L,
                   (∀ a, base (lift a) = towerPoints K M L A.variety a) ∧
                   (∀ a b, ∃ t, lift a + lift b = lift (a+b) + torus t) ∧
                   (∃ a t, c (restrictPoints G (fieldPointArrow K L) R) = lift a + torus t) ∧
                   ∀ a, ∃ (U : (C j).left.Opens) (s : Γ((C j).left,U)),
                     ∀ t, curveFrameSection U s (lift a + incMap j t) = (t.toMul : L)) :
    ∃ T : Finset ℕ, (∀ q ∈ T, Nat.Prime q) ∧
      ∀ (N : ℕ), 0 < N → ∀ Q : fieldRows G L,
        N • Q = restrictPoints G (fieldPointArrow K L) R →
        ∀ M : IntermediateField K L, ∀ [NumberField M] [IsGalois K M] [FiniteDimensional K M],
          M.fixingSubgroup = divStabilizer K L N Q ⊓
            divStabilizer K L N (0 : fieldRows B.variety L) ⊓
            divStabilizer K L N (0 : fieldRows A.variety L) →
          unramifiedOutside K M (T ∪ N.primeFactors) := by
  refine curve_mixed_good_fields G R A B p u v sq b incMap inj hex U₀ model hgB hetA hetB exc hexc ?_
  intro M hM gM dM q hq hn r hr hrq hrU w hw hwr j c base O locMap a
  let torus := (incMap j).comp (curveUnitsHom ((algebraMap M L).comp locMap.toRingHom))
  obtain ⟨lift,proj,law,⟨a₀,t₀,mark⟩,coord⟩ := frames M q hq hn r hrq hrU w j
  have vertical : ∀ t, base (torus t) = 0 := by
    intro t
    apply b.injective
    rw [map_zero]
    exact (hex j _).mpr ⟨_,rfl⟩
  obtain ⟨D,hD,hT,ex⟩ := curve_integral_chart_group base (towerPoints K M L A.variety)
    (towerPoints_injective K M L A.variety) torus vertical lift proj law
  obtain ⟨U,s,read⟩ := coord a
  let m : D := ⟨lift a₀ + torus t₀,D.add_mem (hD a₀) (hT t₀)⟩
  refine ⟨D,fieldRows A.variety L,inferInstance,inferInstance,base.comp D.subtype,
    torus.codRestrict D hT,D.subtype,AddMonoidHom.id _,⟨lift a,hD a⟩,m,U,s,?_,
    Function.injective_id,fun _ => rfl,fun _ => rfl,proj a,mark.symm,read⟩
  intro x hx
  obtain ⟨t,ht⟩ := ex x.val x.property hx
  exact ⟨t,Subtype.ext ht⟩

end Q484.JointCrystal

