import Q484.Spectral.Packing
import Q484.Compression.BlockRank
import Q484.Tensor.Block

namespace Q484.Tensor
open Q484.Spectral Q484.Compression

/-- Padding enlarges the ambient dimension. It does not replicate the correction. -/
theorem packedRank (I H : Type) [Fintype I] [Fintype H] {A r s ρ : ℕ} {U : ℝ}
    (hr : 0 < r) (hU : 0 ≤ U)
    (hρ : (ρ : ℝ) ≤ (A : ℝ) * Fintype.card I * Fintype.card H * (U^500)⁻¹) :
    (ρ : ℝ) ≤ (Fintype.card (Fin r × I) : ℝ) *
      Fintype.card (Fin (packingBound A r s) × H) * (U^500)⁻¹ := by
  have hc : A ≤ r * packingBound A r s :=
    (Nat.le_add_right _ _).trans (packing_capacity A r s hr).1
  have h : (A : ℝ) ≤ (r : ℝ) * packingBound A r s := by exact_mod_cast hc
  refine hρ.trans (mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (pow_nonneg hU 500)))
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  calc
    _ ≤ (r : ℝ) * packingBound A r s * Fintype.card I * Fintype.card H :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity)) (by positivity)
    _ = _ := by ring

theorem packedRank_card (A I H : Type) [Fintype A] [Fintype I] [Fintype H]
    {r s ρ : ℕ} {U : ℝ} (hr : 0 < r) (hU : 0 ≤ U)
    (hρ : (ρ : ℝ) ≤ (Fintype.card ((H × A) × I) : ℝ) * (U^500)⁻¹) :
    (ρ : ℝ) ≤ (Fintype.card (Fin r × I) : ℝ) *
      Fintype.card (Fin (packingBound (Fintype.card A) r s) × H) * (U^500)⁻¹ := by
  apply packedRank I H hr hU
  refine hρ.trans (le_of_eq ?_)
  simp only [Fintype.card_prod, Nat.cast_mul]
  ring

/-- One width works for every station and bit, including an empty family.
Use the supremum of their full rank budgets, not their sum. -/
theorem packedRank_uniform {S : Type} [Fintype S] (A I H : Type)
    [Fintype A] [Fintype I] [Fintype H] {r s : ℕ} {U : ℝ}
    (hr : 0 < r) (hU : 0 ≤ U) (cost : S → ℕ)
    (hc : ∀ a, (cost a : ℝ) ≤ (Fintype.card ((H × A) × I) : ℝ) * (U^500)⁻¹) :
    ∃ ρ : ℕ, (∀ a, cost a ≤ ρ) ∧
      (ρ : ℝ) ≤ (Fintype.card (Fin r × I) : ℝ) *
        Fintype.card (Fin (packingBound (Fintype.card A) r s) × H) * (U^500)⁻¹ := by
  refine ⟨Finset.univ.sup cost, fun a => Finset.le_sup (f := cost) (Finset.mem_univ a), ?_⟩
  apply packedRank_card A I H hr hU
  rw [← Nat.le_floor_iff (by positivity)]
  exact Finset.sup_le fun a _ => Nat.le_floor (hc a)

/-- Replicating an actual block correction costs one rank budget per copy.
The independent global correction is counted only once. -/
theorem repeatedCorrectionRank {A I H : Type} [Fintype A] [Fintype I] [Fintype H]
    [DecidableEq A] [DecidableEq I] (D : A → Matrix H H ℂ)
    (C : Matrix ((H × A) × I) ((H × A) × I) ℂ) :
    (repeatedBlock I (Matrix.blockDiagonal D) + C).rank ≤
      Fintype.card I * (∑ a, (D a).rank) + C.rank := by
  classical
  refine (rankSumBound _ _).trans (Nat.add_le_add ?_ le_rfl)
  unfold repeatedBlock
  refine (rank_blockDiagonal_le _).trans ?_
  simpa using Finset.sum_le_sum (s := (Finset.univ : Finset I))
    (fun _ _ => rank_blockDiagonal_le D)

open Filter Asymptotics

theorem packedRank_eventually {X : Type} {l : Filter X}
    (I H : X → Type) [∀ x, Fintype (I x)] [∀ x, Fintype (H x)]
    (A r s ρ : X → ℕ) (U : X → ℝ)
    (hr : ∀ᶠ x in l, 0 < r x) (hU : ∀ᶠ x in l, 0 ≤ U x)
    (hd : ∀ᶠ x in l, 0 < (A x : ℝ) * Fintype.card (I x) * Fintype.card (H x))
    (h : (fun x => (ρ x : ℝ) /
      ((A x : ℝ) * Fintype.card (I x) * Fintype.card (H x))) =o[l]
        (fun x => ((U x)^500)⁻¹)) :
    ∀ᶠ x in l, (ρ x : ℝ) ≤ (Fintype.card (Fin (r x) × I x) : ℝ) *
      Fintype.card (Fin (packingBound (A x) (r x) (s x)) × H x) * ((U x)^500)⁻¹ := by
  filter_upwards [hr, hU, hd, h.bound one_pos] with x hx hu hdim hb
  apply packedRank (I x) (H x) hx hu
  have hpos : 0 ≤ ((U x)^500)⁻¹ := by positivity
  have hratio : (ρ x : ℝ) / ((A x : ℝ) * Fintype.card (I x) * Fintype.card (H x)) ≤
      ((U x)^500)⁻¹ := by
    refine (le_abs_self _).trans ?_
    simpa only [Real.norm_eq_abs, one_mul, abs_of_nonneg hpos] using hb
  rw [mul_comm]
  exact (div_le_iff₀ hdim).mp hratio

end Q484.Tensor
