import Q484.Readout.Basis

namespace Q484.Readout

variable {A C V ι : Type*} [AddCommGroup A] [AddCommGroup C] [AddCommGroup V]
  [Module ℂ V] {N : ℕ} [NeZero N]

/-- A division point over the splitting field can be chosen to agree
with the specified logarithm b, by adjusting any division point by torsion. -/
theorem choose_period_division (j : A →+ C) (inj : Function.Injective j)
    (cover : ∀ t : C, N • t = 0 → ∃ a, j a = t)
    (exp : V →+ C) (b : V) (Q : A) (hq : N • j Q = exp b) :
    ∃ P : A, N • P = N • Q ∧ j P = exp ((N : ℂ)⁻¹ • b) := by
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne N)
  have h : N • exp ((N : ℂ)⁻¹ • b) = exp b := by
    rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_inv_cancel₀ hn, one_smul]
  obtain ⟨a, ha⟩ := cover (exp ((N : ℂ)⁻¹ • b) - j Q) (by rw [smul_sub, h, hq, sub_self])
  have hp : j (a + Q) = exp ((N : ℂ)⁻¹ • b) := by rw [map_add, ha, sub_add_cancel]
  refine ⟨a + Q, inj ?_, hp⟩
  rw [map_nsmul, map_nsmul, hp, h, hq]

omit [NeZero N] in
theorem period_row_value (j : A →+ C) (exp : V →+ C)
    (e : (ι → ℂ) ≃ₗ[ℂ] V) (b : V) (P : A)
    (hp : j P = exp ((N : ℂ)⁻¹ • b)) (label : (ι → ZMod N) →+ A)
    (hl : ∀ v, j (label v) = periodValue (exp.comp e.toLinearMap.toAddMonoidHom) N v)
    (x : ℕ) (w : ι → ZMod N) :
    j (x • P + label w) =
      exp (((x : ℂ) / N) • b + e (periodFraction N (fun i => ((w i).val : ℤ)))) := by
  rw [map_add, map_nsmul, hp, hl, ← map_nsmul, ← Nat.cast_smul_eq_nsmul ℂ,
    smul_smul, ← div_eq_mul_inv, map_add]
  rfl

theorem period_row_bijective (P : A) (label : (ι → ZMod N) →+ A)
    (hi : Function.Injective label) (hs : ∀ t : A, N • t = 0 → ∃ v, label v = t)
    (x : ℕ) (y : A) (hy : N • y = x • (N • P)) :
    ∃! v, x • P + label v = y := by
  obtain ⟨v, hv⟩ := hs (y - x • P) (by rw [smul_sub, smul_comm N x, hy, sub_self])
  refine ⟨v, by change x • P + label v = y; rw [hv]; abel, ?_⟩
  intro w hw
  change x • P + label w = y at hw
  apply hi
  rw [hv, ← hw, add_sub_cancel_left]

end Q484.Readout

