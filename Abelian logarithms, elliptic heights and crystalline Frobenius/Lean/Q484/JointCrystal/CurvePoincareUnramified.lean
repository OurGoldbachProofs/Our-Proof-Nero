import Q484.JointCrystal.CurveMixedChartUnion
import Q484.JointCrystal.CurveTorusFrames
import Q484.JointCrystal.CurveChartProduct
open CategoryTheory.Limits
open Q484.Height
open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Division Q484.Geometry Q484.Readout Q484.Mixed

variable {K L I : Type} [LinearOrder I] [Fintype I] [Field K] [NumberField K] [Field L] [Algebra K L]
  [IsGalois K L] [IsAlgClosed L] [CharZero L]

open Q484.AddGraph Q484.Projection.ProjectiveChart
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6600000 in
theorem curve_poincare_unramified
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
    [GrpObj (schemeTorus K Unit)] [IsCommMonObj (schemeTorus K Unit)]
    (mul : ∀ (F : Type) [CommRing F] [Algebra K F] (x y : Fˣ),
      schemeTorusPoints K F Unit (fun _ => x * y) =
        schemeTorusPoints K F Unit (fun _ => x) * schemeTorusPoints K F Unit (fun _ => y))
    (i : ∀ j, schemeTorus K Unit ⟶ C j) [∀ j, Mono (i j)] [∀ j, IsMonHom (i j)]
    (zero : ∀ j, i j ≫ p j = 1)
    (ex : ∀ j U (a : U ⟶ C j), a ≫ p j = 1 → ∃ b, b ≫ i j = a)
    (J : PairIndex I → Type) [∀ j, Fintype (J j)]
    (e : ∀ j, A.variety.left ⟶ space (J j) K) [∀ j, IsClosedImmersion (e j)]
    (he : ∀ j, e j ≫ projection (J j) K = A.variety.hom)
    (s : ∀ j k, chartObj A (e j) (fun _ => k) 0 ⟶ C j)
    (hs : ∀ j k, s j k ≫ p j = chartMap A (e j) (fun _ => k) 0)
    [∀ j k, IsOpenImmersion (curveChartProduct (s j k) (i j)).left]
    (U₀ : (Spec (.of (𝓞 K))).Opens) (model : GoodModel A U₀) (hgB : milneGoodModel B)
    (hetA : milneNormalization L A) (hetB : milneNormalization L B) :
    ∃ T : Finset ℕ, (∀ q ∈ T, Nat.Prime q) ∧
      ∀ (N : ℕ), 0 < N → ∀ Q : fieldRows G L,
        N • Q = restrictPoints G (fieldPointArrow K L) R →
        ∀ M : IntermediateField K L, ∀ [NumberField M] [IsGalois K M] [FiniteDimensional K M],
          M.fixingSubgroup = divStabilizer K L N Q ⊓
            divStabilizer K L N (0 : fieldRows B.variety L) ⊓
            divStabilizer K L N (0 : fieldRows A.variety L) →
          unramifiedOutside K M (T ∪ N.primeFactors) := by
  let inc : ∀ j, Additive Lˣ →+ fieldRows (C j) L := fun j =>
    (mapFieldPoints (i j)).comp (curveFieldEquiv mul L).toAddMonoidHom
  refine curve_mixed_chart_union G R A B p u v sq (AddEquiv.refl _) inc ?_ ?_
    U₀ model hgB hetA hetB ?_
  · intro j a b h
    apply (curveFieldEquiv mul L).injective
    apply Additive.toMul.injective
    apply (cancel_mono (i j)).mp
    exact congrArg Additive.toMul h
  · intro j y
    change mapFieldPoints (p j) y = 0 ↔ _
    constructor
    · intro hy
      exact curve_push_exact (p j) (i j) (ex j) _ (curveFieldEquiv mul L)
        (AddMonoidHom.mem_ker.mpr hy)
    · rintro ⟨t,rfl⟩
      change Additive.ofMul (((curveFieldEquiv mul L t).toMul ≫ i j) ≫ p j) = 0
      rw [Category.assoc,zero,MonObj.comp_one]
      rfl
  · intro j
    exact curve_torus_frames A (e j) (he j) (C j) (s j) (p j) (hs j) mul (i j)
      (ex j) (fun k => curve_chart_product (s j k) (i j))
      (mapFieldPoints (L := K) (v ≫ Pi.π C j) (restrictPoints G (fieldPointArrow K K) R))

end Q484.JointCrystal
