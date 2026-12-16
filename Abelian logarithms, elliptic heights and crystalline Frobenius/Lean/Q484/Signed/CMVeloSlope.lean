import Q484.Signed.Isogeny
import Q484.Signed.Matrix

namespace Q484.Signed

variable {K : Type*} [Field K]
variable {l μ ν n A B C D Ai Bi Ci Di : K}

/-- The first column of Frobenius compatibility transports the slope for
any common row in the two cyclic bases. -/
theorem cm_velo_slope (hc : l * ν = n) (hB : B ≠ 0) (hBi : Bi ≠ 0)
    (hf : !![l, μ; 0, ν] * !![A, C; B, D] = !![Ai, Ci; Bi, Di] * !![l, μ; 0, ν])
    (u v : K) :
    l * μ + l ^ 2 * signedSlope A B u v = n * signedSlope Ai Bi u v := by
  have ha : l * A + μ * B = Ai * l := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using
      congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M 0 0) hf
  have hb : ν * B = Bi * l := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using
      congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M 1 0) hf
  apply iso_slope hc
  refine ⟨ν, Prod.ext ?_ rfl⟩
  change μ + l * signedSlope A B u v = ν * signedSlope Ai Bi u v
  apply mul_right_cancel₀ hB
  unfold signedSlope
  rw [add_mul, mul_assoc l, div_mul_cancel₀ _ hB,
    mul_right_comm ν, hb, mul_comm Bi l, mul_assoc l, mul_comm Bi (_ / Bi), div_mul_cancel₀ _ hBi]
  linear_combination ha

/-- Both rows use the same prime and Frobenius trace. -/
theorem cm_velo_slopes (hc : l * ν = n) (hB : B ≠ 0) (hBi : Bi ≠ 0)
    (hf : !![l, μ; 0, ν] * !![A, C; B, D] = !![Ai, Ci; Bi, Di] * !![l, μ; 0, ν])
    (p a : K) :
    (l * μ + l ^ 2 * signedSlope A B (p - (a - 1)^2) (2 - a) =
      n * signedSlope Ai Bi (p - (a - 1)^2) (2 - a)) ∧
    (l * μ + l ^ 2 * signedSlope A B (2 - a) ((1 - p) / p) =
      n * signedSlope Ai Bi (2 - a) ((1 - p) / p)) :=
  ⟨cm_velo_slope hc hB hBi hf _ _, cm_velo_slope hc hB hBi hf _ _⟩

end Q484.Signed

