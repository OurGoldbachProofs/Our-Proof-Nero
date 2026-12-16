import Q484.Tensor.AssignedBlocks

namespace Q484.Tensor
open Q484.Compression

theorem endpoint_mul_bound {X Y Z : Type*} [Fintype X]
    (A : Matrix Y X ℂ) (B : Matrix X Z ℂ) {a b : ℝ}
    (ha : ∀ i j, ‖A i j‖ ≤ a) (hb : ∀ i j, ‖B i j‖ ≤ b) (i : Y) (j : Z) :
    ‖(A * B) i j‖ ≤ (Fintype.card X : ℝ) * a * b := by
  rw [Matrix.mul_apply, mul_assoc]
  refine (norm_sum_le _ _).trans ?_
  have h (x : X) : ‖A i x * B x j‖ ≤ a * b := by
    rw [norm_mul]
    exact mul_le_mul (ha i x) (hb x j) (norm_nonneg _) ((norm_nonneg _).trans (ha i x))
  simpa using Finset.sum_le_sum (s := Finset.univ)
    (f := fun x => ‖A i x * B x j‖) (g := fun _ => a * b) (fun x _ => h x)

theorem assigned_compressed_endpoints {X H A I Y Z : Type*}
    [Fintype X] [Fintype H] [DecidableEq H] [Fintype A] [Fintype I] [DecidableEq I]
    (i : Matrix ((H × A) × I) X ℂ) (p : Matrix X ((H × A) × I) ℂ)
    (out : Matrix Y X ℂ) (input : Matrix X Z ℂ) {U V R : ℝ}
    (hi : ∀ x y, ‖i x y‖ ≤ U) (hq : ∀ x y, ‖p x y‖ ≤ V)
    (ho : ∀ x y, ‖out x y‖ ≤ R) (hx : ∀ x y, ‖input x y‖ ≤ R) :
    let J := inclusion (assignedEquiv H A I).toEmbedding
    (∀ x y, ‖(out * p * J.transpose) x y‖ ≤ (Fintype.card X : ℝ) * R * V) ∧
      ∀ x y, ‖(J * (i * input)) x y‖ ≤ (Fintype.card X : ℝ) * R * U := by
  classical
  intro J
  let e := (assignedEquiv H A I).toEmbedding
  constructor
  · intro x y
    obtain ⟨z,rfl⟩ := (assignedEquiv H A I).surjective y
    have h (B : Matrix Y ((H × A) × I) ℂ) :
        (B * (inclusion e).transpose) x (e z) = B x z := by
      simp [Matrix.mul_apply, inclusion, Function.swap, e.injective.eq_iff]
    exact (congrArg norm (h (out * p))).le.trans (endpoint_mul_bound out p ho hq x z)
  · intro x y
    obtain ⟨z,rfl⟩ := (assignedEquiv H A I).surjective x
    have h (B : Matrix ((H × A) × I) Z ℂ) :
        (inclusion e * B) (e z) y = B z y := by
      simp [Matrix.mul_apply, inclusion, e.injective.eq_iff]
    refine (congrArg norm (h (i * input))).le.trans ?_
    exact (endpoint_mul_bound i input hi hx z y).trans_eq (by ring)

end Q484.Tensor
