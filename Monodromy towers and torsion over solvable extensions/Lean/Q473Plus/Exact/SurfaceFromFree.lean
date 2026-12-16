import Q473Plus.Exact.SurfaceDynkin
import Q473Plus.Exact.FreeDynkin
namespace Q473Plus.Exact
open Q473Plus.Surface NormedSpace
variable {p : ℕ} [Fact p.Prime]

theorem free_high {A : Type} [NormedRing A] [NormedAlgebra ℚ_[p] A]
    [Module ℤ_[p] A] [CompleteSpace A] (B : A →ₗ[ℤ_[p]] A →ₗ[ℤ_[p]] A)
    (br : ∀ x y, B x y = x*y-y*x) (ref : FreeLieReferences p) (a : ExpWord) :
    highWords B (fun x y => a.series p x y) := by
  apply projected_high B a (fun x y Q hz he n _ => formal_inverse _ Q hz he n)
  intro x y n hn
  apply log_projection B br a x y n hn
  apply transport_free_log
  unfold FreeLog
  rw [raw_log_part]
  exact (free_lie_word ref a).2 n

theorem surface_from_free_lie (ref : FreeLieReferences p) : SurfaceBCH p :=
  surfaceDynkin (highProduct _ (free_high (opBracket p) (fun _ _ => rfl) ref .pair))
    (highComm _ (free_high (opBracket p) (fun _ _ => rfl) ref .commutator))
end Q473Plus.Exact
