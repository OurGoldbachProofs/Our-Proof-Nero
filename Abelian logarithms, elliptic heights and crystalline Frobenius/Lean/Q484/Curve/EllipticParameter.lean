import Q484.Curve.AlgebraicPermutation
import Q484.Geometry.Limit

namespace Q484.Curve
open Q484.Geometry Filter Topology
noncomputable section

variable {D K : Type*} [Field D] [CharZero D] [DecidableEq D]
  [NontriviallyNormedField K] [CharZero K]

def ellipticParameter : (descentCurve D).Point → D
  | .zero => 0
  | .some x y _ => -x / y

theorem ellipticParameter_cm (i : D) (hi : i^2 = -1) (P : (descentCurve D).Point) :
    ellipticParameter (ellipticCM i hi P) = i * ellipticParameter P := by
  have hinv : i⁻¹ = -i := inv_eq_of_mul_eq_one_right (by rw [mul_neg, ← sq, hi, neg_neg])
  cases P with
  | zero => exact (mul_zero i).symm
  | some x y h =>
    change -(-x) / (i*y) = i * (-x / y)
    rw [div_eq_mul_inv,mul_inv_rev,hinv,div_eq_mul_inv]
    ring

theorem elliptic_log_cm (p : ℕ) (ι : D →+* K) (i : D) (hi : i^2 = -1)
    (L : (descentCurve D).Point →+ K)
    (hn : ∀ x, ParameterLimit (K := K) p (ι ∘ ellipticParameter) x (L x))
    (x : (descentCurve D).Point) : L (ellipticCM i hi x) = ι i • L x := by
  apply parameterLimit_unique (K := K) p (ι ∘ ellipticParameter) _ (hn _)
  obtain ⟨n,hpos,h⟩ := hn x
  refine ⟨n,hpos,fun m hm => ?_⟩
  have hl := (h m hm).const_mul (ι i)
  have he : ι i * ((m*n) • L x) = (m*n) • (ι i • L x) := by
    simp only [nsmul_eq_mul, smul_eq_mul]
    ring
  rw [he] at hl
  refine hl.congr' (Eventually.of_forall fun k => ?_)
  simp only [Function.comp_apply, ← map_nsmul (ellipticCM i hi),
    ellipticParameter_cm, map_mul, smul_eq_mul]
  ring

end
end Q484.Curve

