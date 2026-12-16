import Q473Plus.Cad.StageCore
import Q473Plus.Cad.FixedStage
import Q473Plus.Cad.MatrixChart
open Set Filter LieAlgebra NormedSpace
namespace Q473Plus.Cad
variable {G A L : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedRing A] [Algebra ℚ A] [LieRing L] [LieAlgebra ℚ L]
def retainedKernel (ρ : G →* Aˣ) (f : L →ₗ[ℚ] A) (D : LieIdeal ℚ L) : Subgroup G where
  carrier := {g | ∀ y ∈ retainedSum D, (ρ g : A) * f y = f y * (ρ g : A)}
  one_mem' := by intro y _; simp
  mul_mem' := by
    intro a b ha hb y hy
    rw [map_mul,Units.val_mul,mul_assoc,hb y hy,← mul_assoc,ha y hy,mul_assoc]
  inv_mem' := by
    intro a ha y hy
    rw [map_inv]
    exact (show Commute (ρ a : A) (f y) from ha y hy).units_inv_left

theorem retainedKernel_closed (ρ : G →* Aˣ) (hc : Continuous fun g => (ρ g : A))
    (f : L →ₗ[ℚ] A) (D : LieIdeal ℚ L) :
    IsClosed (retainedKernel ρ f D : Set G) := by
  change IsClosed {g : G | ∀ y ∈ retainedSum D, (ρ g : A) * f y = f y * (ρ g : A)}
  simp only [setOf_forall]
  exact isClosed_iInter fun y => isClosed_iInter fun _ =>
    isClosed_eq (hc.mul continuous_const) (continuous_const.mul hc)
end Q473Plus.Cad
