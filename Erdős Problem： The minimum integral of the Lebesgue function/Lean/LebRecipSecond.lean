import LebRecipSecondKernel
import LebRecipSecondFrac
import LebReflectCircle
open Real
open scoped Real
namespace Leb

theorem reciprocal_B {n : ℕ} {x : Fin n → ℝ} (hx : Interior x) (hn : 2 ≤ n)
    (hr : 0 < r n) (hlt : r n < 1) (t : ℝ) :
    (1-r n^(2*n-2))*‖1-((r n : ℂ)*cis t)^2‖ / (2 * π * ‖F x ((r n : ℂ)*cis t)‖) ≤ smoothB x t :=
  ReciprocalB.bound hn hr hlt t (fun _ => F_inv x) (F_conj x) (fun _ => F_ne x) (fractions hx hn)

#print axioms reciprocal_B
end Leb
