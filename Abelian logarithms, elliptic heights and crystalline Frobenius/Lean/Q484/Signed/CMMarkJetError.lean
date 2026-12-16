import Q484.Signed.CMMarkConvolution

namespace Q484.Signed

variable {K X : Type} [NormedField K] {d : ℕ}

structure CMJetBound (rank : X → ℕ) (A B : ℝ) (M : Matrix X X K) : Prop where
  zero : ∀ i j, rank i < rank j → M i j = 0
  bound : ∀ i j, ‖M i j‖ ≤ A * B^(rank i - rank j)

structure CMJetError (rank : X → ℕ) (A B δ : ℝ) (M D : Matrix X X K) : Prop where
  left : CMJetBound rank A B M
  right : CMJetBound rank A B D
  diff : CMJetBound rank (A*δ) B (M-D)

variable {rank : X → ℕ} {A B C δ : ℝ} {M D P Q : Matrix X X K}

theorem CMJetError.error (h : CMJetError rank A B δ M D) (i j : X) :
    ‖M i j - D i j‖ ≤ A * B^(rank i - rank j) * δ := by
  simpa only [Matrix.sub_apply, mul_right_comm A δ] using h.diff.bound i j

theorem cm_mark_jet_bound (S : Finset (Fin d → ℕ))
    (hS : ∀ i ∈ S, ∀ t, t ≤ i → t ∈ S)
    (a : (Fin d → ℕ) → K) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : ∀ t ∈ S, ‖a t‖ ≤ A * B^(∑ i, t i)) :
    CMJetBound (fun r : ↥S => ∑ i, r.val i) A B (cmJetMatrix S a) := by
  constructor
  · intro r s hlt
    have hn : ¬ s.val ≤ r.val := fun e =>
      (not_le.mpr hlt) (Finset.sum_le_sum (fun i _ => e i))
    simp only [cmJetMatrix, Matrix.of_apply, if_neg hn]
  · intro r s
    by_cases he : s.val ≤ r.val
    · have hs : (∑ i, (r.val - s.val) i) = (∑ i, r.val i) - ∑ i, s.val i := by
        apply Eq.symm
        apply Nat.sub_eq_of_eq_add
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun i _ => (Nat.sub_add_cancel (he i)).symm)
      simpa only [cmJetMatrix, Matrix.of_apply, if_pos he, hs] using
        ha (r.val-s.val) (hS _ r.property _ tsub_le_self)
    · simp only [cmJetMatrix, Matrix.of_apply, if_neg he, norm_zero]
      exact mul_nonneg hA (pow_nonneg hB _)

theorem cm_mark_jet_diff (S : Finset (Fin d → ℕ))
    (hS : ∀ i ∈ S, ∀ t, t ≤ i → t ∈ S)
    (a b : (Fin d → ℕ) → K) (hA : 0 ≤ A) (hB : 0 ≤ B) (hδ : 0 ≤ δ)
    (he : ∀ t ∈ S, ‖a t - b t‖ ≤ A * B^(∑ i, t i) * δ) :
    CMJetBound (fun r : ↥S => ∑ i, r.val i) (A*δ) B (cmJetMatrix S a - cmJetMatrix S b) := by
  have eq : cmJetMatrix S a - cmJetMatrix S b = cmJetMatrix S (a-b) := by
    ext r s : 1
    by_cases h : s.val ≤ r.val <;> simp only [Matrix.sub_apply, cmJetMatrix,
      Matrix.of_apply, h, if_true, if_false, Pi.sub_apply, sub_self]
  rw [eq]
  apply cm_mark_jet_bound S hS _ (mul_nonneg hA hδ) hB
  intro t ht
  rw [mul_right_comm A δ]
  exact he t ht

theorem cm_mark_jet_error (S : Finset (Fin d → ℕ))
    (hS : ∀ i ∈ S, ∀ t, t ≤ i → t ∈ S)
    (a b : (Fin d → ℕ) → K) (hA : 0 ≤ A) (hB : 0 ≤ B) (hδ : 0 ≤ δ)
    (ha : ∀ t ∈ S, ‖a t‖ ≤ A * B^(∑ i, t i))
    (hb : ∀ t ∈ S, ‖b t‖ ≤ A * B^(∑ i, t i))
    (he : ∀ t ∈ S, ‖a t - b t‖ ≤ A * B^(∑ i, t i) * δ) :
    CMJetError (fun r : ↥S => ∑ i, r.val i) A B δ (cmJetMatrix S a) (cmJetMatrix S b) :=
  ⟨cm_mark_jet_bound S hS a hA hB ha, cm_mark_jet_bound S hS b hA hB hb,
    cm_mark_jet_diff S hS a b hA hB hδ he⟩

variable [IsUltrametricDist K]

theorem CMJetBound.add (h : CMJetBound rank A B M) (g : CMJetBound rank A B D) :
    CMJetBound rank A B (M+D) := by
  constructor
  · intro i j hij
    rw [Matrix.add_apply, h.zero i j hij, g.zero i j hij, zero_add]
  · intro i j
    rw [Matrix.add_apply]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h.bound i j) (g.bound i j))

variable [Fintype X]

theorem CMJetBound.mul (h : CMJetBound rank A B M) (g : CMJetBound rank C B D)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hB : 0 ≤ B) :
    CMJetBound rank (A*C) B (M*D) := by
  constructor
  · intro i j hij
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : rank i < rank k
    · rw [h.zero i k hk, zero_mul]
    · rw [g.zero k j (by omega), mul_zero]
  · intro i j
    rw [Matrix.mul_apply]
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
    intro k _
    by_cases hi : rank i < rank k
    · rw [h.zero i k hi, zero_mul, norm_zero]
      positivity
    by_cases hj : rank k < rank j
    · rw [g.zero k j hj, mul_zero, norm_zero]
      positivity
    rw [norm_mul]
    refine (mul_le_mul (h.bound i k) (g.bound k j) (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [show rank i - rank j = (rank i - rank k) + (rank k - rank j) by omega, pow_add]
    ring

theorem CMJetError.mul (h : CMJetError rank A B δ M D) (g : CMJetError rank C B δ P Q)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hB : 0 ≤ B) (hδ : 0 ≤ δ) :
    CMJetError rank (A*C) B δ (M*P) (D*Q) := by
  refine ⟨h.left.mul g.left hA hC hB, h.right.mul g.right hA hC hB, ?_⟩
  have hl := h.diff.mul g.left (mul_nonneg hA hδ) hC hB
  have hr := h.right.mul g.diff hA (mul_nonneg hC hδ) hB
  rw [mul_right_comm A δ C] at hl
  rw [← mul_assoc A C δ] at hr
  have eq : M*P - D*Q = (M-D)*P + D*(P-Q) := by
    rw [sub_mul, mul_sub]
    abel
  rw [eq]
  exact hl.add hr

end Q484.Signed
