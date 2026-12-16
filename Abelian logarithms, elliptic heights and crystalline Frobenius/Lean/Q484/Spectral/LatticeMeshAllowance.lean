import Q484.Spectral.LatticeMesh
import Q484.Spectral.LatticeBoundaryBits
import Q484.Spectral.SweepGrid

namespace Q484.Spectral
noncomputable section
open Real
open scoped Classical
attribute [local instance] FixedPorts.positive

variable {r R : ℕ} {J : Type} [Fintype J] (P : J → FixedPorts r R)
  (x : Fin r → ℝ × ℝ) (origin : ℝ × ℝ) (hR : 0 < R) {δ : ℝ} (hδ : 0 < δ)

def latticeMeshLoss :=
  ∑ y, cartesianLength (latticePhysical P x origin y)
    (latticeMeshMap P x origin hR hδ y).val *
    (log (Fintype.card (latticeBoundaryAlphabet P y)) / log 2)

theorem latticeMeshLoss_bound :
    latticeMeshLoss P x origin hR hδ ≤
      (R : ℝ)^(r+2) * ((2 * ∑ a, ((P a).sites.card : ℝ) * r * (P a).m) * δ) := by
  have hb (y : ↥(latticeLocations P)) :
      0 ≤ log (Fintype.card (latticeBoundaryAlphabet P y)) / log 2 := by
    letI : Nonempty (latticeBoundaryAlphabet P y) := ⟨fun _ _ _ _ => 0⟩
    exact div_nonneg (log_nonneg (by exact_mod_cast (Nat.succ_le_of_lt
      (Fintype.card_pos (α := latticeBoundaryAlphabet P y))))) (log_nonneg (by norm_num))
  refine (latticeMeshMap_transport P x origin hR hδ _ hb).trans ?_
  refine (mul_le_mul_of_nonneg_left (latticeBoundaryBits P) (by positivity : 0 ≤ 2 * δ)).trans ?_
  exact le_of_eq (by ring)

theorem latticeMeshAllowance {M A L l u before after : ℝ} (p : GridProfile r R l u)
    (physical : before ≤ gridAllowance r R M A L l u 0 0 p)
    (move : after ≤ before + latticeMeshLoss P x origin hR hδ) :
    after ≤ gridAllowance r R M A L l u
      (2 * ∑ a, ((P a).sites.card : ℝ) * r * (P a).m) δ p := by
  refine move.trans ((add_le_add physical (latticeMeshLoss_bound P x origin hR hδ)).trans ?_)
  unfold gridAllowance
  exact le_of_eq (by ring)

end
end Q484.Spectral

