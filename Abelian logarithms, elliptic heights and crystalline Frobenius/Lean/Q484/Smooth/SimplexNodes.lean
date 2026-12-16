import Q484.Smooth.MultiJet

namespace Q484.Smooth
open Matrix
noncomputable section

variable {d J N : ℕ} [NeZero N]

def simplexNode (M : Matrix (Fin d) (Fin d) ℂ) (q : Fin d → ZMod N)
    (a : JetIndex d J) : Fin d → ℂ :=
  M *ᵥ ((fun j => ((q j).val : ℂ)) + (N : ℂ) • (fun j => (a.val j : ℂ)))

theorem simplexNode_inverse (M D : Matrix (Fin d) (Fin d) ℂ) (h : D * M = 1)
    (q : Fin d → ZMod N) (a : JetIndex d J) :
    ((N : ℂ)⁻¹ • D) *ᵥ simplexNode M q a +
      (-((N : ℂ)⁻¹ • (fun j => ((q j).val : ℂ)))) = fun j => (a.val j : ℂ) := by
  rw [simplexNode, Matrix.smul_mulVec, Matrix.mulVec_mulVec, h, Matrix.one_mulVec,
    smul_add, inv_smul_smul₀ (Nat.cast_ne_zero.mpr (NeZero.ne N))]
  abel

theorem simplexNode_bound (M : Matrix (Fin d) (Fin d) ℂ)
    (q : Fin d → ZMod N) (a : JetIndex d J) {B : ℝ} (hM : ∀ i j, ‖M i j‖ ≤ B)
    (i : Fin d) :
    ‖simplexNode M q a i‖ ≤ d * (B * (N + (N : ℝ) * J)) := by
  unfold simplexNode Matrix.mulVec dotProduct
  refine (norm_sum_le _ _).trans ?_
  have hs : ∀ j, ‖M i j * (((q j).val : ℂ) + (N : ℂ) * (a.val j : ℂ))‖ ≤
      B * (N + (N : ℝ) * J) := by
    intro j
    rw [norm_mul]
    have hj := (Finset.single_le_sum (f := a.val) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j)).trans a.property.le
    refine mul_le_mul (hM i j) ((norm_add_le _ _).trans ?_) (norm_nonneg _) ((norm_nonneg _).trans (hM i j))
    rw [norm_mul, Complex.norm_natCast, Complex.norm_natCast, Complex.norm_natCast]
    exact add_le_add (Nat.cast_le.mpr (ZMod.val_lt _).le)
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hj) (by positivity))
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => hs j)

end
end Q484.Smooth
