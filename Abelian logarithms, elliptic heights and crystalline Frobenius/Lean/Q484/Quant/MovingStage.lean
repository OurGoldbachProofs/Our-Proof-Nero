import Q484.Quant.MinorLimit
import Q484.Quant.PowerLevel

namespace Q484.Quant
open Filter Topology
variable {ι K : Type} [Fintype ι] [DecidableEq ι] [NormedField K] [CharZero K]
    {r u : ℕ} {E : ℝ} {z : ι → K}

noncomputable def QuantitativeInput.rowBits (x : QuantitativeInput r u E z)
    (A C : ℝ) (n j : ℕ) : ℕ :=
  if j = 0 then ⌈C⌉₊ else ⌈C * (1 + x.powerStage A n (j-1))⌉₊

theorem QuantitativeInput.moving_stage (x : QuantitativeInput r u E z)
    (hk : 1 ≤ ((Fintype.card ι * r : ℕ) : ℝ))
    {A C : ℝ} (hA : 1 ≤ A) (hC : 0 ≤ C) (j : ℕ → ℕ)
    (hj : ∀ᶠ n in atTop, j n < u) :
    Tendsto (fun n => x.powerStage A n (j n)) atTop atTop ∧
    Tendsto (fun n => (x.rowBits A C n (j n) : ℝ) * Real.log (x.powerStage A n (j n))
        / x.powerStage A n (j n)) atTop (𝓝 0) := by
  have hA' := zero_lt_one.trans_le hA
  have select {P : ℕ → ℕ → Prop} (h : ∀ i < u, ∀ᶠ n in atTop, P n i) :
      ∀ᶠ n in atTop, P n (j n) := by
    have h' : ∀ᶠ n in atTop, ∀ i ∈ Finset.range u, P n i :=
      (eventually_all_finset _).mpr fun i hi => h i (Finset.mem_range.mp hi)
    exact (h'.and hj).mono fun n hn => hn.1 _ (Finset.mem_range.mpr hn.2)
  refine ⟨tendsto_atTop.mpr fun b => select (P := fun n i => b ≤ x.powerStage A n i)
    (fun i hi => (x.powerStage_tendsto hA' hi).eventually (eventually_ge_atTop b)), ?_⟩
  have fixed (i : ℕ) (hi : i < u) :
      Tendsto (fun n => (x.rowBits A C n i : ℝ) * Real.log (x.powerStage A n i)
        / x.powerStage A n i) atTop (𝓝 0) := by
    by_cases h : i = 0
    · subst i
      have h0 := ((isLittleO_log_rpow_atTop (show (0:ℝ) < 1 by norm_num)).tendsto_div_nhds_zero.comp
        (x.powerStage_tendsto hA' hi)).const_mul (⌈C⌉₊ : ℝ)
      simpa only [Function.comp_apply, Real.rpow_one, rowBits, if_true, mul_zero,
        mul_div_assoc] using h0
    · simpa only [rowBits, if_neg h] using x.minor_limit hk hA (x.powerStage A)
        (fun n => by rw [powerStage]) (fun n l hl _ => x.powerStage_step A n l hl)
        i (by omega) hi C hC
  intro s hs
  exact select (P := fun n i => (x.rowBits A C n i : ℝ) * Real.log (x.powerStage A n i)
    / x.powerStage A n i ∈ s) (fun i hi => (fixed i hi).eventually hs)

end Q484.Quant
