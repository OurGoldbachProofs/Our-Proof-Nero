import Q484.Compression.Selections

namespace Q484.Upper
open Q484.Compression

theorem selectionCardBound (α β : Type) [Fintype α] [Fintype β] :
    Fintype.card ↥(allSelections α β) ≤ (Fintype.card β + 1)^Fintype.card α := by
  classical
  let code := fun (s : ↥(allSelections α β)) (a : α) =>
    if h : ∃ b, (a,b) ∈ s.val then some h.choose else none
  have mem (s : ↥(allSelections α β)) (a : α) (b : β) :
      (a,b) ∈ s.val ↔ code s a = some b := by
    unfold code
    split
    · rename_i h
      constructor
      · intro hb
        exact congrArg some ((mem_allSelections _).mp s.property a _ _ h.choose_spec hb)
      · intro eq
        exact (Option.some.inj eq) ▸ h.choose_spec
    · rename_i h
      exact iff_of_false (fun hb => h ⟨b,hb⟩) (by simp)
  have hinj : Function.Injective code := by
    intro s t h
    apply Subtype.ext
    ext ⟨a,b⟩
    rw [mem s, mem t, h]
  simpa only [Fintype.card_fun, Fintype.card_option] using Fintype.card_le_of_injective code hinj

theorem nodeSelections (γ : Type) [Fintype γ] (k : ℕ) {X R a c₁ z₁ : ℝ}
    (hx : 1 ≤ X) (hX : X ≤ R^a) (hr : 2 * (Fintype.card γ : ℝ) + 1 ≤ R)
    (hc : (3*a+1)*k ≤ c₁)
    (hz : c₁ * Real.log R ≤ R^z₁ * Real.log 2) :
    let κ₃ := ↥(allSelections (Fin k) (Fin ⌈X^3⌉₊ × γ))
    (Fintype.card κ₃ : ℝ) ≤ R^c₁ ∧
    (Fintype.card κ₃ : ℝ) ≤ (2 : ℝ)^(R^z₁) := by
  intro κ₃
  have hR : 1 ≤ R := by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card γ)]
  have hR' : 0 < R := zero_lt_one.trans_le hR
  have h3 : 1 ≤ X^3 := one_le_pow₀ hx
  have hceil : (⌈X^3⌉₊ : ℝ) ≤ 2 * X^3 := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ X^3 by linarith)]
  have hbase : (⌈X^3⌉₊ : ℝ) * Fintype.card γ + 1 ≤ R^(3*a+1) := by
    rw [Real.rpow_add hR', Real.rpow_one, mul_comm (3 : ℝ) a,
      Real.rpow_mul hR'.le, Real.rpow_ofNat]
    calc
      _ ≤ 2 * X^3 * Fintype.card γ + X^3 :=
        add_le_add (mul_le_mul_of_nonneg_right hceil (Nat.cast_nonneg _)) h3
      _ = X^3 * (2 * (Fintype.card γ : ℝ) + 1) := by ring
      _ ≤ _ := mul_le_mul (pow_le_pow_left₀ (by linarith) hX _) hr (by positivity) (by positivity)
  have bound : (Fintype.card κ₃ : ℝ) ≤ R^c₁ := by
    have h := selectionCardBound (Fin k) (Fin ⌈X^3⌉₊ × γ)
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h
    refine le_trans ((Nat.cast_le (α := ℝ)).mpr h) ?_
    push_cast
    refine (pow_le_pow_left₀ (by positivity) hbase k).trans ?_
    rw [← Real.rpow_mul_natCast hR'.le]
    exact Real.rpow_le_rpow_of_exponent_le hR hc
  refine ⟨bound, bound.trans ?_⟩
  rw [Real.rpow_def_of_pos hR', Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact Real.exp_le_exp.mpr (by linarith)

end Q484.Upper
