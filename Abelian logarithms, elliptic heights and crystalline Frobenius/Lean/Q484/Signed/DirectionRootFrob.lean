import Q484.Signed.DirectionRootPR
import Q484.Signed.Matrix

namespace Q484.Signed
open scoped Matrix
variable {L : Type*} [Field L]

theorem direction_inverse_roots (p a : L) (roots : Fin 2 → L) (hp : p ≠ 0)
    (h : ∀ j, roots j ^ 2 - a * roots j + p = 0) (hne : roots 0 ≠ roots 1) :
    (∀ j, a * (roots j)⁻¹ - p * (roots j)⁻¹ ^ 2 = 1) ∧ (roots 0)⁻¹ ≠ (roots 1)⁻¹ := by
  refine ⟨fun j => ?_, fun e => hne (inv_injective e)⟩
  have hj := h j
  have hz : roots j ≠ 0 := by
    intro e
    exact hp (by simpa [e] using hj)
  field_simp
  linear_combination -hj

/-- In the basis (ω, φω), the eigencomponent functional is [1, ρ].
The companion matrix here is the one in signedChange. -/
theorem direction_frob_eval (p a ρ : L) (hp : p ≠ 0) (he : a * ρ - p * ρ ^ 2 = 1)
    (v : Fin 2 → L) :
    let F : Matrix (Fin 2) (Fin 2) L := !![0, -(1 / p); 1, a / p]
    let w := (1 - F) ^ 2 *ᵥ v
    w 0 + ρ * w 1 = (1 - ρ) ^ 2 * (v 0 + ρ * v 1) := by
  intro F w
  have step (u : Fin 2 → L) : ((1 - F) *ᵥ u) 0 + ρ * ((1 - F) *ᵥ u) 1 =
      (1 - ρ) * (u 0 + ρ * u 1) := by
    have e : ρ * (a / p) - 1 / p = ρ ^ 2 := by
      rw [← mul_div_assoc, ← sub_div, div_eq_iff hp]
      linear_combination he
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    simp [F, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    linear_combination -(u 1) * e
  unfold w
  rw [pow_two, ← Matrix.mulVec_mulVec, step, step, pow_two, mul_assoc]

theorem rootPR_frob (p a A B : L) (roots : Fin 2 → L) (hp : p ≠ 0)
    (hd : p + 1 - a ≠ 0) (h : ∀ j, roots j ^ 2 - a * roots j + p = 0)
    (hne : roots 0 ≠ roots 1) (v : Fin 2 → L) (u : Bool) :
    let F : Matrix (Fin 2) (Fin 2) L := !![0, -(1 / p); 1, a / p]
    let w := (1 - F) ^ 2 *ᵥ v
    rootPR A B (fun j => (roots j)⁻¹) (fun j => w 0 + (roots j)⁻¹ * w 1) u =
      if u then -B * v 1 else v 0 + A * v 1 := by
  intro F w
  obtain ⟨he, hn⟩ := direction_inverse_roots p a roots hp h hne
  have hu (j : Fin 2) : 1 - (roots j)⁻¹ ≠ 0 := by
    intro e
    have hj := he j
    rw [← sub_eq_zero.mp e, one_pow, mul_one, mul_one] at hj
    apply hd
    linear_combination -hj
  have hw (j : Fin 2) : w 0 + (roots j)⁻¹ * w 1 =
      1 * ((1 - (roots j)⁻¹)^2 * (v 0 + (roots j)⁻¹ * v 1)) := by
    rw [one_mul]
    exact direction_frob_eval p a _ hp (he j) v
  exact (rootPR_eval A B (fun j => (roots j)⁻¹) (fun j => w 0 + (roots j)⁻¹ * w 1)
    hn hu 1 (v 0) (v 1) hw u).trans (one_mul _)

end Q484.Signed
