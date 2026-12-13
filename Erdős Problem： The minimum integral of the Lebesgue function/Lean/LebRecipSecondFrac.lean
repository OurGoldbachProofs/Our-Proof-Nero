import LebRecipSecondFracNorm
import LebNearMomPoly
import LebReflectCircleDeriv
open Complex
namespace Leb
theorem fractions {n : ℕ} {x : Fin n → ℝ} (hx : Interior x) (hn : 2 ≤ n) :
    ∃ c : Fin n × Bool → ℂ, (∀ j, ‖c j‖ = atom x j) ∧
      ∀ z : ℂ, F x z ≠ 0 → (1-z^2)/F x z = ∑ j, c j * (1/(1-z*cis (-phi x j))) := by
  refine ⟨fun j => (1 - cis (phi x j)^2) / (-cis (phi x j) * ∏ k ∈ Finset.univ.erase j,
        (cis (phi x j) - cis (phi x k))), ?_,
    frac_sum hn (cis_phi_inj hx)⟩
  intro j
  have h := Fpoly_deriv hx j
  rw [Fpoly_deriv_prod] at h
  exact frac_norm _ _ _ _ h
#print axioms fractions
end Leb
