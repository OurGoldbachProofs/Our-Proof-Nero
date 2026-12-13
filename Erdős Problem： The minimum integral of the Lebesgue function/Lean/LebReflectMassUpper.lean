import LebReflectAngular
import LebReflectMassA
import LebReflectMassB
open Real
open scoped Real
namespace Leb
variable {n : ℕ} {x : Fin n → ℝ}

theorem massA_upper (hn : 2 ≤ n) (hx : Interior x) : massA x ≤ 8 * integral x := by
  have ha := massA_lower hn hx
  have hb := massB_lower hn hx
  have h := mass_product hn hx
  nlinarith [Real.pi_gt_three]

theorem massB_upper (hn : 2 ≤ n) (hx : Interior x) : massB x ≤ 8 * integral x := by
  have ha := massA_lower hn hx
  have hb := massB_lower hn hx
  have h := mass_product hn hx
  nlinarith [Real.pi_gt_three]
#print axioms massA_upper
#print axioms massB_upper
end Leb
