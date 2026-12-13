import LebRecipProduct
import LebRecipBound
open Real
namespace Leb
theorem reciprocal_lemma {n : ℕ} {x : Fin n → ℝ} (hn : 20 ≤ n) (hx : Interior x)
    (hi : integral x ≤ 100 * Real.log n) (t : ℝ) :
    let z := (r n : ℂ) * cis t
    ‖(1-z^2)*F x z‖ / π - 9600 / (n:ℝ)^18 ≤ smoothA x t ∧
    ‖1-z^2‖ / (2 * π * ‖F x z‖) - 3200 / (n:ℝ)^18 ≤ smoothB x t := by
  obtain ⟨hr,ht,_,hb⟩ := recip_radius hn
  have hn' : 2 ≤ n := by omega
  have hp : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  obtain ⟨ma,_,bx⟩ := smooth_upper hn hx hi t
  constructor
  · apply le_trans _ (first_bound hx hn' hr ht t)
    apply sub_le_sub_left
    calc
      _ = 6*(massA x/(1-r n))*r n^(2*n-2) := by ring
      _ ≤ 6*(1600*n)*(1/(n:ℝ)^19) := mul_le_mul (by linarith) hb (by positivity) (by positivity)
      _ = _ := by field_simp; norm_num
  · apply reciprocal_error_B hn (by positivity) bx
    rw [← mul_div_assoc]
    exact reciprocal_B hx hn' hr ht t
#print axioms reciprocal_lemma
end Leb
