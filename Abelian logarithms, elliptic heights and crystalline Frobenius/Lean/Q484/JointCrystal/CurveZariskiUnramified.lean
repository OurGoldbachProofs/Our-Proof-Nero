import Q484.JointCrystal.CurveLocalFrames
import Q484.JointCrystal.CurvePoincareUnramified
import Q484.JointCrystal.CurveChartIsOpen
import Q484.JointCrystal.CurveTorusMultiplication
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
theorem curve_zariski_unramified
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
    (comult :
      schemeTorusPoints K (torusRing K Bool) Unit
          (fun _ => curveUniversalUnits K true * curveUniversalUnits K false) =
      schemeTorusPoints K (torusRing K Bool) Unit (fun _ => curveUniversalUnits K true) *
      schemeTorusPoints K (torusRing K Bool) Unit (fun _ => curveUniversalUnits K false))
    (i : ∀ j, schemeTorus K Unit ⟶ C j) [∀ j, Mono (i j)] [∀ j, IsMonHom (i j)]
    (zero : ∀ j, i j ≫ p j = 1)
    (ex : ∀ j U (a : U ⟶ C j), a ≫ p j = 1 → ∃ b, b ≫ i j = a)
    {J : Type} [Fintype J]
    (e : A.variety.left ⟶ space J K) [IsClosedImmersion e]
    (he : e ≫ projection J K = A.variety.hom)
    (sections : ∀ j (a : A.variety.left), ∃ V : A.variety.left.Opens, a ∈ V ∧
      ∃ s : openSource A.variety V ⟶ C j, s ≫ p j = openArrow A.variety V)
    (hgA : milneGoodModel A) (hgB : milneGoodModel B)
    (hetA : milneNormalization L A) (hetB : milneNormalization L B) :
    ∃ T : Finset ℕ, (∀ q ∈ T, Nat.Prime q) ∧
      ∀ (N : ℕ), 0 < N → ∀ Q : fieldRows G L,
        N • Q = restrictPoints G (fieldPointArrow K L) R →
        ∀ M : IntermediateField K L, ∀ [NumberField M] [IsGalois K M] [FiniteDimensional K M],
          M.fixingSubgroup = divStabilizer K L N Q ⊓
            divStabilizer K L N (0 : fieldRows B.variety L) ⊓
            divStabilizer K L N (0 : fieldRows A.variety L) →
          unramifiedOutside K M (T ∪ N.primeFactors) := by
  obtain ⟨U₀,⟨model⟩⟩ := hgA
  have mul := curve_torus_multiplication K comult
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
    exact curve_local_frames A e he (C j) (p j) (sections j) mul (i j) (ex j) (zero j)
      (mapFieldPoints (L := K) (v ≫ Pi.π C j) (restrictPoints G (fieldPointArrow K K) R))

end Q484.JointCrystal
