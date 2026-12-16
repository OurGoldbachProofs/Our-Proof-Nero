import Q484.Compression.AssembleGlobal

namespace Q484.Compression.GlobalInputs
open Q484.Smooth Q484.Tensor Q484.Readout
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

variable {σ : Type} [Fintype σ] [DecidableEq σ] {n₀ : ℕ}
    {Ξ X D κ W : Type} {k m J d₀ N : ℕ} {full : Finset σ} {q : Fin n₀ → ℕ}
    [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W] [NeZero N]
    [∀ i, NeZero (N * q i)] (u : GlobalInputs Ξ X D κ W k m J d₀ N full q)

theorem inv_le_bound (hm : 2 ≤ m) (hf : 0 < full.card) (he : u.ε ≤ 1) (hb : 1 ≤ u.b₁)
    (hcard : letI := u.finH
      0 < Fintype.card ((↥full → u.H × Fin m) ×
        (JetIndex (fullᶜ).card J × ((↥full → D) × (W × (Fin k → Fin N)))))) :
    u.ε⁻¹ ≤ u.bound := by
  letI := u.finH
  let η := (↥full → D) × (W × (Fin k → Fin N))
  have hsize : (1 : ℝ) ≤ Fintype.card ((↥full → u.H × Fin m) × (JetIndex (fullᶜ).card J × η)) := by
    change 0 < Fintype.card ((↥full → u.H × Fin m) × (JetIndex (fullᶜ).card J × η)) at hcard
    exact_mod_cast hcard
  have hchar : (1 : ℝ) ≤ Fintype.card (AddChar u.H ℂ × Fin m) := by
    have h : Nonempty (AddChar u.H ℂ × Fin m) := ⟨(1, ⟨0, by omega⟩)⟩
    exact_mod_cast (Fintype.card_pos (α := AddChar u.H ℂ × Fin m))
  have h1 : 1 ≤ u.ε⁻¹ := one_le_inv₀ u.hε |>.mpr he
  have h0 : 0 ≤ u.ε⁻¹ := zero_le_one.trans h1
  have hleft {a b : ℝ} (ha : 1 ≤ a) (h : u.ε⁻¹ ≤ b) : u.ε⁻¹ ≤ a * b :=
    h.trans (le_mul_of_one_le_left (h0.trans h) ha)
  have hright {a b : ℝ} (hb' : 1 ≤ b) (h : u.ε⁻¹ ≤ a) : u.ε⁻¹ ≤ a * b :=
    h.trans (le_mul_of_one_le_right (h0.trans h) hb')
  have hpow {a : ℝ} {n : ℕ} (hn : 1 ≤ n) (ha : u.ε⁻¹ ≤ a) : u.ε⁻¹ ≤ a ^ n :=
    ha.trans (by simpa only [pow_one] using pow_le_pow_right₀ (h1.trans ha) hn)
  unfold bound
  refine le_trans ?_ (le_max_left _ _)
  refine hleft hsize (hright hb ?_)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]
  refine hpow hf (hleft hchar (hleft le_rfl (hright ?_ (hleft ?_ ?_))))
  · exact_mod_cast Nat.factorial_pos m
  · exact one_le_pow₀ (by linarith [u.hL])
  · rw [← inv_pow]
    exact hpow (by omega) le_rfl

end Q484.Compression.GlobalInputs
