import Q484.Upper.NodeSelectionScale
import Q484.Scales.CriterionBudget
import Q484.Compression.CollapsedRank

namespace Q484.TraceNext
open Q484.Compression Q484.Scales Filter
open scoped Classical
set_option synthInstance.maxSize 8192

/-- Keeping each proper selection and merging the full selections over
the same block cannot increase the alphabet size. -/
theorem collapsedSelectionCount (k B d : ℕ) (hd : 0 < d) :
    let S := allSelections (Fin k) (Fin B × Fin d)
    let P := ↥((fullSelectionIndices (Fin k) (Fin B × Fin d))ᶜ)
    Fintype.card (P ⊕ (Fin k → Fin B)) ≤ Fintype.card ↥S := by
  intro S P
  have h := Finset.card_le_univ (fullSelectionIndices (Fin k) (Fin B × Fin d))
  rw [card_fullSelectionIndices,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_fin,Fintype.card_fin] at h
  have hl := Nat.pow_le_pow_left (Nat.le_mul_of_pos_right B hd) k
  unfold P S
  rw [Fintype.card_sum,Fintype.card_coe,Finset.card_compl,card_fullSelectionIndices,
    Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin,
    Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
  omega

set_option maxHeartbeats 1200000 in
/-- All six cardinality bounds in directedInstall hold on a single tail
for every exponent z ≥ 1, with c = z. -/
theorem paperCounts {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    (k : ℕ) {d : ℕ} (hd : 0 < d) :
    ∀ᶠ i in atTop, ∀ z : ℝ, 1 ≤ z →
      let m := seq i
      let B := ⌈X m^3⌉₊
      let N := m^k
      let α := Fin k
      let β := Fin B
      let S₁ := allSelections α (β × Fin d)
      let P₁ := ↥((fullSelectionIndices α (β × Fin d))ᶜ)
      let F₁ := collapsedFull P₁ (α → β)
      let R₁ := smoothR m
      let R₀ := 2*R₁
      (Fintype.card (P₁ ⊕ (α → β)) : ℝ) ≤ 2^(R₀^z) ∧
      (Fintype.card ↥S₁ : ℝ) ≤ 2^(R₀^z) ∧
      (Fintype.card ↥S₁ : ℝ) ≤ R₁^z ∧
      ((F₁ᶜ).card:ℝ) ≤ (2:ℝ)^(R₁^(2*z)) ∧
      (F₁.card:ℝ) ≤ R₀^z ∧
      ((N^(d^k):ℕ) : ℝ) ≤ (2:ℝ)^(R₁^(2*z)) := by
  filter_upwards [Q484.Upper.nodeSelectionScale scale (Fin d) k one_pos one_pos,
    scale.m_top.eventually (Q484.Scales.grid_size (k := 1) one_pos (k*d^k)),
    (scale.U_R 1 1 one_pos).bound one_pos,
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 1)] with i hS hN hU hr
  intro z hz m B N α β S₁ P₁ F₁ R₁ R₀
  have hr1 : 1 ≤ R₁ := hr
  have hr0 : R₁ ≤ R₀ := by unfold R₀; linarith
  have hpow : R₁^z ≤ R₀^z :=
    Real.rpow_le_rpow (zero_le_one.trans hr1) hr0 (by linarith)
  have hR := Real.rpow_le_rpow_of_exponent_le hr1 hz
  have hR' := Real.rpow_le_rpow_of_exponent_le hr1 (by linarith : (1:ℝ) ≤ 2*z)
  have hcount : (Fintype.card (P₁ ⊕ (α → β)) : ℝ) ≤ Fintype.card ↥S₁ :=
    Nat.cast_le.mpr (collapsedSelectionCount k B d hd)
  have hκ := hS.2.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (hR.trans hpow))
  have hsel := hS.1.trans hR
  refine ⟨hcount.trans hκ,hκ,hsel,?_,?_,?_⟩
  · exact ((Nat.cast_le.mpr (Finset.card_le_univ (F₁ᶜ))).trans hcount).trans
      (hS.2.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hR'))
  · exact ((Nat.cast_le.mpr (Finset.card_le_univ F₁)).trans hcount).trans (hsel.trans hpow)
  · have hu : (auxU 1 m:ℝ) ≤ R₁ := by
      simpa only [Real.rpow_one,Real.norm_eq_abs,Nat.abs_cast,
        abs_of_pos (smoothR_pos _),one_mul] using hU
    rw [Real.rpow_one] at hR'
    refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (hu.trans hR'))
    rw [Real.rpow_natCast]
    unfold N m
    rw [← pow_mul]
    exact_mod_cast hN

end Q484.TraceNext
