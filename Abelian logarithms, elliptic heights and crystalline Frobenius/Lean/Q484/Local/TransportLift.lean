import Q484.Local.GlobalLift
import Q484.Local.Unscale

namespace Q484.Local

variable {K F I J : Type*} [Field K] [NormedField F] [Algebra K F]
  [Fintype I] [Fintype J]

/-- The global expression with the common denominator of global_scaled_lift
maps exactly to the local matrix used by unscaledLiftBounds. -/
theorem map_lift_entry (p e : ℕ) (U : Matrix I J K) (V : Matrix J I K)
    (i j : I) :
    algebraMap K F (∑ k, U i k / (p : K) ^ e * (V k j / (p : K) ^ e)) =
      (((p : F) ^ e)⁻¹ • U.map (algebraMap K F) *
        (((p : F) ^ e)⁻¹ • V.map (algebraMap K F))) i j := by
  rw [map_sum, Matrix.mul_apply]
  refine Finset.sum_congr rfl ?_
  intro k _
  simp only [map_mul, map_inv₀, map_pow, map_natCast, Matrix.smul_apply,
    Matrix.map_apply, smul_eq_mul, div_eq_mul_inv]
  ring

theorem transport_scaled_lift
    (ultra : ∀ x y : F, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (p e : ℕ) (hp : 0 < p) {L P : ℝ} (hL : 0 < L)
    (hn : ‖(p : F)‖ = (p : ℝ)⁻¹) (hlog : ‖(p : F)‖ = Real.exp (-L * Real.log 2))
    (E : Matrix I I F) (A : Matrix I J F) (B : Matrix J I F)
    (U : Matrix I J K) (V : Matrix J I K)
    (factor : E = A * B) (dim : Fintype.card J ≤ E.rank)
    (ha : ∀ i k, ‖(p : F) ^ e * A i k‖ ≤ 1)
    (hb : ∀ k j, ‖(p : F) ^ e * B k j‖ ≤ 1)
    (hu : ∀ i k, ‖algebraMap K F (U i k) - (p : F) ^ e * A i k‖ ≤
      ((p : ℝ) ^ (2 * e + ⌈40 * P / L⌉₊ + 1))⁻¹)
    (hv : ∀ k j, ‖algebraMap K F (V k j) - (p : F) ^ e * B k j‖ ≤
      ((p : ℝ) ^ (2 * e + ⌈40 * P / L⌉₊ + 1))⁻¹) :
    let lift : Matrix I I K := Matrix.of fun i j =>
      ∑ k, U i k / (p : K) ^ e * (V k j / (p : K) ^ e)
    (lift.map (algebraMap K F)).rank ≤ E.rank ∧
    ∀ i j, ‖(E - lift.map (algebraMap K F)) i j‖ ≤ (2 : ℝ) ^ (-40 * P) := by
  intro lift
  have heq : lift.map (algebraMap K F) =
      ((p : F) ^ e)⁻¹ • U.map (algebraMap K F) *
        (((p : F) ^ e)⁻¹ • V.map (algebraMap K F)) := by
    ext i j
    exact map_lift_entry p e U V i j
  rw [heq]
  apply unscaledLiftBounds ultra hL hlog e E A _ B _ factor dim
  · intro i k
    have small := (hu i k).trans (inv_le_one_of_one_le₀
      (one_le_pow₀ (by exact_mod_cast (show 1 ≤ p from hp) : (1 : ℝ) ≤ p)))
    have h := (ultra (algebraMap K F (U i k) - (p : F) ^ e * A i k)
      ((p : F) ^ e * A i k)).trans (max_le small (ha i k))
    rw [sub_add_cancel] at h
    exact h
  · exact hb
  · intro i k
    rw [norm_sub_rev, hn, inv_pow]
    exact hu i k
  · intro k j
    rw [norm_sub_rev, hn, inv_pow]
    exact hv k j

end Q484.Local
