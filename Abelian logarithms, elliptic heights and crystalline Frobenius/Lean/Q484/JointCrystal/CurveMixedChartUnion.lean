import Q484.JointCrystal.CurveMixedChart
open CategoryTheory.Limits
open Q484.Height
open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Division Q484.Geometry Q484.Readout Q484.Mixed

variable {K L I : Type} [LinearOrder I] [Fintype I] [Field K] [NumberField K] [Field L] [Algebra K L]
  [IsGalois K L] [IsAlgClosed L] [CharZero L]

set_option maxHeartbeats 4000000 in
theorem curve_mixed_chart_union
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
    (frames : ∀ j, ∃ S : Finset ℕ, (∀ q ∈ S, Nat.Prime q) ∧
      ∀ q : ℕ, q.Prime → q ∉ S → ∀ r : Ideal (𝓞 K), r.IsMaximal →
        r.LiesOver (Ideal.span {(q : ℤ)}) →
        ∀ (M : IntermediateField K L) [NumberField M]
          (w : Ideal (𝓞 M)) [w.IsMaximal] [w.LiesOver r],
          let torus := (incMap j).comp (curveUnitsHom
            ((algebraMap M L).comp (curveFrameInclusion w).toRingHom))
          ∃ lift : fieldRows A.variety M → fieldRows (C j) L,
            (∀ a, mapFieldPoints (p j) (lift a) = towerPoints K M L A.variety a) ∧
            (∀ a b, ∃ t, lift a + lift b = lift (a+b) + torus t) ∧
            (∃ a t, towerPoints K K L (C j) (mapFieldPoints (L := K) (v ≫ Pi.π C j)
              (restrictPoints G (fieldPointArrow K K) R)) = lift a + torus t) ∧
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
  classical
  choose bad primes good using frames
  refine curve_mixed_chart_fields G R A B p u v sq b incMap inj hex U₀ model hgB hetA hetB
    (Finset.univ.biUnion bad) ?_ ?_
  · intro q h
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp h
    exact primes j q hj
  intro M hM gM dM q hq hn r hr hrq _ w hw hwr j c base O locMap torus
  have hj : q ∉ bad j := fun h => hn (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, h⟩)
  obtain ⟨lift, proj, law, ⟨a, t, mark⟩, coord⟩ := good j q hq hj r hr hrq M w
  refine ⟨lift, proj, law, ⟨a, t, ?_⟩, coord⟩
  refine Eq.trans ?_ mark
  have h : towerArrow K K L ≫ fieldPointArrow K K = fieldPointArrow K L := by
    apply Over.OverMorphism.ext
    exact Over.w (towerArrow K K L)
  change Additive.ofMul ((fieldPointArrow K L ≫ R.toMul) ≫ (v ≫ Pi.π C j)) =
    Additive.ofMul (towerArrow K K L ≫ (fieldPointArrow K K ≫ R.toMul) ≫ (v ≫ Pi.π C j))
  rw [← h]
  simp only [Category.assoc]

end Q484.JointCrystal
