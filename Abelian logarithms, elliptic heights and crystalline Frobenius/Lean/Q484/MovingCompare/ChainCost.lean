import Q484.MovingCompare.ChainField

namespace Q484.MovingCompare

theorem perturbation_cost {n : ℕ} {prec radius L ε overhead : ℝ}
    (hr : radius ≤ 3 * (2 : ℝ)^(-2 * prec)) (hl : 0 ≤ L)
    (he : ε ≤ (2 : ℝ)^(-2 * prec))
    (h : (n : ℝ) * (3 * L + 1) ≤ (2 : ℝ)^overhead) :
    (n : ℝ) * (L * radius + ε) ≤ (2 : ℝ)^(-2 * prec + overhead) := by
  rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  refine (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hr hl) he)
    (Nat.cast_nonneg n)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (2 : ℝ)^(-2 * prec)))
  exact le_of_eq (by ring)

set_option maxHeartbeats 1200000 in
theorem factor_cost {J : Type} [Fintype J]
    (b A Lip shift : J → ℝ) {radius L ε : ℝ}
    (hr : 0 ≤ radius) (hl : 0 ≤ L) (he : 0 ≤ ε)
    (hA : ∀ j, A j ≤ b j / 2) (hb : ∀ j, 1 ≤ b j)
    (hc : ∀ j, Lip j ≤ L * b j) (hs : ∀ j, shift j ≤ ε * b j)
    (hsmall : L * radius + ε ≤ 1/2)
    {prec loss : ℝ}
    {overhead : ℝ}
    (hcount : (Fintype.card J : ℝ) * (L * radius + ε) ≤ (2 : ℝ)^(-2 * prec + overhead))
    (hsize : ∏ j, b j ≤ (2 : ℝ)^(prec - overhead - loss)) :
    let δ := fun _ : J => L * radius + ε
    1 ≤ ∏ j, b j ∧ 0 ≤ ∑ j, δ j ∧
    (∀ j, Lip j * radius + shift j ≤ δ j * b j) ∧
    (∀ j, A j + δ j * b j ≤ b j) ∧
    ((∑ j, δ j) * ∏ j, b j) * (2 : ℝ)^loss ≤ (2 : ℝ)^(-prec) := by
  intro δ
  have hp : 1 ≤ ∏ j, b j := Finset.one_le_prod₀ (fun j _ => hb j)
  refine ⟨hp, Finset.sum_nonneg (fun j _ => by unfold δ; positivity), ?_, ?_, ?_⟩
  · intro j
    refine (add_le_add (mul_le_mul_of_nonneg_right (hc j) hr) (hs j)).trans_eq ?_
    unfold δ
    ring
  · intro j
    have h := mul_le_mul_of_nonneg_right hsmall (zero_le_one.trans (hb j))
    unfold δ
    linarith only [h, hA j]
  · have hd : ∑ j, δ j ≤ (2 : ℝ)^(-2 * prec + overhead) := by
      simpa [δ, mul_add] using hcount
    refine (mul_le_mul_of_nonneg_right (mul_le_mul hd hsize
      (zero_le_one.trans hp) (by positivity)) (by positivity : 0 ≤ (2 : ℝ)^loss)).trans_eq ?_
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring

theorem station_cost {n s t : ℕ} {R P : ℝ} (hR : 1 ≤ R) (hP : 0 ≤ P)
    (hn : 0 < n) (ht : t ≤ s) :
    (n : ℝ) * R * ((n : ℝ)^t * ((t+1 : ℕ) : ℝ) * R^t) * P ≤
      (n : ℝ) * R * ((n : ℝ)^s * ((s+1 : ℕ) : ℝ) * R^s) * P := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hR' := zero_le_one.trans hR
  apply mul_le_mul_of_nonneg_right _ hP
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact mul_le_mul (mul_le_mul (pow_le_pow_right₀ hn' ht)
    (by exact_mod_cast Nat.add_le_add_right ht 1) (by positivity) (by positivity))
    (pow_le_pow_right₀ hR ht) (by positivity) (by positivity)

end Q484.MovingCompare


