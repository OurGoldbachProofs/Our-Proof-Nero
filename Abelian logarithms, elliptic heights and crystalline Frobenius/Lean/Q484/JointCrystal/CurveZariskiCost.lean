import Q484.JointCrystal.CurveZariskiUnramified
import Q484.JointCrystal.CurveActualCost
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
open Filter Q484.Division Q484.Geometry Q484.Readout Q484.Mixed

variable {K L I : Type} [LinearOrder I] [Fintype I] [Field K] [NumberField K] [Field L] [Algebra K L]
  [IsGalois K L] [IsAlgClosed L] [CharZero L]

open Q484.AddGraph Q484.Projection.ProjectiveChart
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6600000 in
theorem curve_zariski_cost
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
    (hetA : milneNormalization L A) (hetB : milneNormalization L B)
    (M : ℕ → IntermediateField K L)
    [∀ t, NumberField (M t)] [∀ t, IsGalois K (M t)] [∀ t, FiniteDimensional K (M t)]
    [∀ t, IsScalarTower ℚ K (M t)]
    (N m : ℕ → ℕ) [∀ t, NeZero (N t)] (k b : ℕ)
    (hm : Tendsto m atTop atTop) (hn : ∀ t, N t ≤ m t ^ k)
    (hd : ∀ t, Module.finrank K (M t) ≤ N t ^ b)
    (Q : ∀ t, schemePoints G (Over.mk (fieldSpecMap K (M t))))
    (hQ : ∀ t, N t • Q t = restrictPoints G (fieldPointArrow K (M t)) R)
    (ker : ∀ t, (M t).fixingSubgroup = divStabilizer K L (N t) (towerPoints K (M t) L G (Q t)) ⊓
      divStabilizer K L (N t) (0 : fieldRows B.variety L) ⊓
      divStabilizer K L (N t) (0 : fieldRows A.variety L))
    (fw : ∀ t T, fwDifferentBound K (M t) T) :
    ∃ C : ℝ, ∀ᶠ t in atTop, 0 < m t ∧ C ≤ (m t : ℝ) ∧
      (Module.finrank ℚ (M t) : ℝ) + Q484.Division.rootDiscr (M t) ≤
        C * ((m t ^ k : ℕ) : ℝ) ^ (b + 1) ∧
      Real.logb 2 (Module.finrank ℚ (M t) : ℝ) +
      Real.logb 2 |(NumberField.discr (M t) : ℝ)| / (Module.finrank ℚ (M t) : ℝ) ≤
      ((2 * (k * (b + 1) + 1) : ℕ) : ℝ) * Real.logb 2 (m t : ℝ) := by
  exact curve_actual_field_cost G R A B
    (curve_zariski_unramified G R A B p u v sq comult i zero ex e he sections hgA hgB hetA hetB)
    M N m k b hm hn hd Q hQ ker fw

end Q484.JointCrystal

