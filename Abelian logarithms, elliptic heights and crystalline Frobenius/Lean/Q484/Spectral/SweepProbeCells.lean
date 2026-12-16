import Q484.Spectral.SweepCells
import Q484.Spectral.SweepProbeSelector

namespace Q484.Spectral
open Real Finset
open scoped Classical
noncomputable section
variable {C I S : Type} [Fintype C] [Fintype I] [Fintype S]
    [Nonempty C] [Nonempty I] {l u : ℝ}

theorem sweepProbeCells (p : ↥(sweepProfiles C I l u)) (P : C → OrdinarySystem S)
    (D : S → Type) [∀ i, Fintype (D i)] (V : C → I → Fin 3 → (∀ i, D i) → ℂ)
    (a δ : C → ℝ) (R r : ℕ) (M A L : ℝ)
    (hC : Fintype.card C = R^r) (hI : Fintype.card I = R^3)
    (hR : 0 < R) (hM : 0 ≤ M) (ha : M ≤ A) (hL : 0 ≤ L)
    (hd : ∀ c, 0 ≤ δ c)
    (scale : ∀ c, a c ∈ Set.Icc (0:ℝ) (L + δ c))
    (single : ∀ c i j, V c i j ≠ 0 →
      a c * (log ((P c).value D (V c i j)) / log 2) ≤
        if j = 0 then M + δ c else A + δ c) :
    let v := (∑ c, sweepFraction p.val c) / Fintype.card C
    v ∈ Set.Icc (0:ℝ) 1 ∧ v ≤ l+u ∧
    ∑ c, sweepCellValue p P D V a c ≤
      (R : ℝ)^(r+3) * (M + (l+u)*(A-M) + L*patternEntropy v) +
        ∑ c, 3 * (Fintype.card I : ℝ) * δ c := by
  intro v
  let cell := fun c => sweepCellValue p P D V a c -
    3 * (Fintype.card I : ℝ) * δ c - (Fintype.card I : ℝ) * M
  have ham := sub_nonneg.mpr ha
  have hsel : ∀ c, cell c ≤ ((p.val c 0).val : ℝ) * 0 +
      ((p.val c 1).val + (p.val c 2).val : ℝ) * (A-M) +
      L * (log ((sweepLocalWords I (p.val c)).card : ℝ) / log 2) := by
    intro c
    rw [mul_zero, zero_add]
    by_cases hn : ∑ x ∈ sweepLocalWords I (p.val c), sweepCellTensor D (V c) x = 0
    · unfold cell sweepCellValue
      rw [hn, (P c).zero, Real.log_zero, zero_div, mul_zero]
      have hc := hd c
      have hlog := (sweepProbeLog p c).1
      refine le_trans (b := (0:ℝ)) (sub_nonpos.mpr ?_) ?_
      · exact le_trans (sub_nonpos.mpr (by positivity)) (by positivity)
      · exact add_nonneg (mul_nonneg (by positivity) ham) (mul_nonneg hL hlog)
    · exact sweepProbeSelector_profile (P c) D (V c) p c (a c) L M A (δ c)
        (scale c).1 (scale c).2 (hd c) (single c) hn
  obtain ⟨hv, hu, h⟩ := sweepProfileCost p cell R r 0 (A-M) L hC hI hR le_rfl ham hL hsel
  refine ⟨hv, hu, ?_⟩
  rw [← Finset.sum_div, div_le_iff₀ (by positivity : (0 : ℝ) < R)] at h
  unfold cell at h
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, hC, Nat.cast_pow, pow_add (R : ℝ) r 2] at h
  rw [pow_add (R : ℝ) r 3]
  have ht : (Fintype.card I : ℝ) = (R : ℝ)^3 := by rw [hI,Nat.cast_pow]
  rw [ht] at h ⊢
  unfold v
  rw [hC, Nat.cast_pow]
  linarith only [h]

end
end Q484.Spectral
