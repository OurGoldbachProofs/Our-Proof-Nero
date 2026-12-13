import LebInverseKernel
namespace Leb
variable {d a u : ℝ}
private theorem g_partial (hd : 0 < d) (ha : 0 < a) :
    (1 - g d a)/a = (4*(a/(a^2+d^2))-a/(a^2+(2*d)^2))/3 := by
  unfold g
  field_simp
  ring
private theorem K_partial (hd : 0 < d) (a u : ℝ) :
    a/(a^2+d^2)+u/(u^2+d^2) = 2*(a+u)*Kd d a u := by
  unfold Kd kernel
  field_simp
  ring
theorem K_formula (hd : 0 < d) (ha : 0 < a) (hu : 0 < u) :
    ((1 - g d a)/a + (1 - g d u)/u)/(2*(a+u)) = Kraw d a u := by
  rw [g_partial hd ha,g_partial hd hu,div_eq_iff (by positivity)]
  unfold Kraw
  linarith only [K_partial hd a u, K_partial (show 0 < 2*d by positivity) a u]
#print axioms K_formula
end Leb
