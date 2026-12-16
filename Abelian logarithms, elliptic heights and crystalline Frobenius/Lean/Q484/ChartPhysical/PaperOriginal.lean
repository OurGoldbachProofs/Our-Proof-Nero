import Q484.Local.WholeRank
import Q484.Arch.JetOperator

namespace Q484.ChartPhysical
open Q484.Arch Q484.Local Q484.Tensor
set_option maxHeartbeats 1200000
variable {G Y β F : Type} [Fintype G] [Fintype Y] [DecidableEq Y] [Field F]

/-- Keep the original small error unchanged. The entire change made by
the right correction belongs to the low rank part. -/
theorem paperOriginal {S : Finset β} (idx : Y ≃ G × ↥S)
    (τ : F →+* ℂ) (raw U : Matrix Y Y F) (shift : Matrix Y Y ℂ)
    {bad : Finset G} {cc M m : ℕ} {R T : ℝ}
    (hR : 1 ≤ R) (hbad : bad.card * ⌊R⌋₊^40 ≤ 2 * Fintype.card G)
    (hU : ((1 - U).rank : ℝ) * R^31 ≤ (Fintype.card Y : ℝ) * (2 * (cc:ℝ)))
    (hbits : (Fintype.card Y : ℝ) * (1/2:ℝ)^(M/4) ≤ (2:ℝ)^(-(m:ℝ)*R^T))
    (hphys : ∃ D E : Matrix Y Y ℂ, raw.map τ = shift + D + E ∧
      D.rank ≤ bad.card * S.card ∧ ∀ i j, ‖E i j‖ ≤ (1/2:ℝ)^(M/4)) :
    let A := (raw * U).map τ
    let op := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Y)
    ∃ D E : Matrix Y Y ℂ, A = shift + D + E ∧
      D.rank * ⌊R⌋₊^31 ≤ (2*cc+2) * Fintype.card Y ∧
      ‖op E‖ ≤ (2:ℝ)^(-(m:ℝ)*R^T) ∧
      ‖op D‖ ≤ ‖op A‖ + ‖op shift‖ + (2:ℝ)^(-(m:ℝ)*R^T) := by
  intro A op
  obtain ⟨D,E,hde,hd,he⟩ := hphys
  have he' : ‖op E‖ ≤ (2:ℝ)^(-(m:ℝ)*R^T) :=
    (jetMatrix_opNorm_le E (B := (1/2:ℝ)^(M/4)) (by positivity) he).trans hbits
  have hcorr : (A - raw.map τ).rank ≤ (1 - U).rank := by
    have h : A - raw.map τ = ((-raw) * (1 - U)).map τ := by
      rw [neg_mul, mul_sub, mul_one, neg_sub]
      apply Matrix.ext
      intro i j
      exact (map_sub τ ((raw * U) i j) (raw i j)).symm
    rw [h]
    exact (wave_rank_scalar τ _).trans (Matrix.rank_mul_le_right _ _)
  have hu : (1 - U).rank * ⌊R⌋₊^31 ≤ Fintype.card Y * (2*cc) := by
    have hf : (⌊R⌋₊ : ℝ)^31 ≤ R^31 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (zero_le_one.trans hR)) _
    exact_mod_cast (mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg (1-U).rank)).trans hU
  have hr : D.rank * ⌊R⌋₊^31 ≤ 2 * Fintype.card Y := by
    have hf : 1 ≤ ⌊R⌋₊ := Nat.floor_pos.mpr hR
    have hy : Fintype.card Y = Fintype.card G * S.card := by
      rw [Fintype.card_congr idx, Fintype.card_prod, Fintype.card_coe]
    calc
      _ ≤ bad.card * S.card * ⌊R⌋₊^40 :=
        Nat.mul_le_mul hd (pow_le_pow_right₀ hf (by decide : 31 ≤ 40))
      _ = bad.card * ⌊R⌋₊^40 * S.card := by ring
      _ ≤ 2 * Fintype.card G * S.card := Nat.mul_le_mul_right _ hbad
      _ = _ := by rw [hy, Nat.mul_assoc]
  refine ⟨A - raw.map τ + D, E, by rw [hde]; abel, ?_, he', ?_⟩
  · refine (Nat.mul_le_mul_right _ ((rankSumBound _ _).trans (Nat.add_le_add hcorr le_rfl))).trans ?_
    rw [Nat.add_mul]
    exact (Nat.add_le_add hu hr).trans (le_of_eq (by ring))
  · rw [show A - raw.map τ + D = A - shift - E by rw [hde]; abel, map_sub, map_sub]
    exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) he')

end Q484.ChartPhysical
#print axioms Q484.ChartPhysical.paperOriginal
