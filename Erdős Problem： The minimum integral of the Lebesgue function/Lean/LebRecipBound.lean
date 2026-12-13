import LebRecipUpper
import LebReflectMassUpper
namespace Leb
theorem smooth_upper {n : ℕ} (hn : 20 ≤ n) {x : Fin n → ℝ} (hx : Interior x)
    (hi : integral x ≤ 100*Real.log n) (θ : ℝ) :
    massA x / (1-r n) ≤ 1600*n ∧ smoothA x θ ≤ 1600*n ∧ smoothB x θ ≤ 1600*n :=
  smooth_upper_of_mass hn (massA_upper (by omega) hx) (massB_upper (by omega) hx) hi θ
#print axioms smooth_upper
end Leb
