import Q484.Height.MarkedRestrict
import Q484.Readout.Tower

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Q484.Height
open Q484.Geometry Q484.Readout
noncomputable section
universe u

variable (K L Ω : Type u) [Field K] [Field L] [Field Ω]
  [Algebra K L] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω]
  (E : Over (Spec (.of K))) [GrpObj E] [IsCommMonObj E]
  (N : ℕ) (P : schemePoints E (Over.mk (𝟙 (Spec (.of K)))))

theorem markedTower_injective :
    Function.Injective (markedBaseChange N (towerPoints K L Ω E)
      (restrictPoints E (fieldPointArrow K L) P)) :=
  markedBaseChange_injective N _ _ (towerPoints_injective K L Ω E)

variable [Normal K L]

theorem markedTower_fixed (σ : Ω ≃ₐ[K] Ω) :
    σ • towerPoints K L Ω E (restrictPoints E (fieldPointArrow K L) P) =
      towerPoints K L Ω E (restrictPoints E (fieldPointArrow K L) P) := by
  rw [← towerPoints_commutes,smul_extendPoints]

theorem markedTower_action (σ : Ω ≃ₐ[K] Ω)
    (z : MarkedDivision N (restrictPoints E (fieldPointArrow K L) P)) :
    markedBaseChange N (towerPoints K L Ω E) _
      (markedTranslate N _ (fun g => smul_extendPoints g P) (σ.restrictNormal L) z) =
      markedTranslate N _ (markedTower_fixed K L Ω E P) σ
        (markedBaseChange N (towerPoints K L Ω E) _ z) :=
  markedBaseChange_action N (towerPoints K L Ω E) _ _ _ _ _
    (towerPoints_commutes K L Ω E σ) z

end
end Q484.Height
