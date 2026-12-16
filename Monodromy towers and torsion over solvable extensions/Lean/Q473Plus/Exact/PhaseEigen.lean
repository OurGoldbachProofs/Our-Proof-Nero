import Q473Plus.Exact.PhaseCommon
import Q473Plus.Exact.FixedSupport
namespace Q473Plus.Exact
open Module Filter Topology NormedSpace Q473Plus.Cad
variable {p : ℕ} [Fact p.Prime] {N : Type} [Fintype N] [DecidableEq N]
    (H : Subgroup (Matrix.GeneralLinearGroup N ℤ_[p]))
    (P : Module.End ℚ_[p] (N → ℚ_[p]))
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 800000
attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
attribute [local instance] cornerModule
variable (T : LieSubalgebra ℚ_[p] (Module.End ℚ_[p] (LinearMap.range P)))
    [LieAlgebra.IsSemisimple ℚ_[p] T]
local notation "Idx" => SimpleIndex ℚ_[p] T
variable [Fintype (SimpleIndex ℚ_[p] T)]
variable {B K J : Type} (f : K → N → ℚ_[p]) (w : B → J → T)
theorem phase_eigen (proj : ∀ x, P (P x) = P x)
    (kill : ∀ k, P (f k) = 0) (r : Option Idx → ℚ) (zero : r none = 0)
    (pos : ∀ i, 0 < r (some i)) (s : B) (j : K ⊕ (J × N)) (i : Option Idx) :
    P (phaseVectors P T f w s j i) =
      if 0 < r i then phaseVectors P T f w s j i else 0 := by
  rcases j with k | ⟨j,l⟩
  · cases i <;> simp [phaseVectors,kill,zero]
  · cases i with
    | none => simp [phaseVectors,phaseBlock]
    | some i =>
      rw [if_pos (pos i)]
      exact corner_fix P ((atomProj i (w s j)).val (P.rangeRestrict
        (P (integralInclusion (Pi.single l 1))))) proj
end Q473Plus.Exact
