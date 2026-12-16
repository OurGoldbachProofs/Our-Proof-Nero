import Q484.Criterion.PairedModel
import Q484.Spectral.StationFamily
import Q484.Spectral.Geometry
import Q484.Spectral.LaurentNodes

namespace Q484.Criterion
open Real Q484.Spectral

theorem stationTermsCard {Places V Emb : Type}
    [Fintype Places] [Fintype V] [DecidableEq V] [Fintype Emb]
    {p g e gridSize N : ℕ}
    (hp : Fintype.card Places ≤ 2^p) (hg : gridSize ≤ 2^g)
    (he : Fintype.card Emb ≤ 2^e)
    (hs : p + (g * Fintype.card V + e) ≤ N) :
    Fintype.card (Places × (V → Fin gridSize) × Emb) ≤ 2^N := by
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  refine (Nat.mul_le_mul hp (Nat.mul_le_mul (Nat.pow_le_pow_left hg _) he)).trans ?_
  rw [← pow_mul, ← pow_add, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) hs

set_option maxRecDepth 4096 in
theorem stationBudget {Γ Terms : Type} [Fintype Terms] [Nonempty Terms]
    {steps digits degree N t : ℕ} {U delta saving : ℝ}
    (family : StationFamily steps U Γ)
    (hdelta : delta ≤ U^2) (ht : U^100 ≤ (t : ℝ))
    (hs : saving = (sqrt (1 + 4 * ((U^20)⁻¹)^2) - 1) / 2)
    (hl : digits * degree ≤ 2^N) (hj : Fintype.card Terms ≤ 2^N)
    (hn : (N : ℝ) ≤ U^2)
    (edge : ℕ → ℝ) (he : ∀ i : Fin (steps+1), 0 ≤ edge i.val) :
    ∃ overhead base : ℝ, 0 ≤ base ∧
      family.scale * (log (Fintype.card (PairedIndex digits degree Terms)) / log 2) ≤ overhead ∧
      base = (t : ℝ) * ∑ i ∈ (Finset.univ : Finset (Fin (steps+1))), edge i.val ∧
      (t : ℝ) * (∑ i : Fin (steps+1), edge i.val) ≤ base ∧
      1 + delta * (log 3 / log 2) + overhead < (t : ℝ) * saving / 2 := by
  have hu : 2 ≤ U := le_trans (by norm_num : (2 : ℝ) ≤ 40) family.hu
  have hu1 : 1 ≤ U := le_trans (by norm_num : (1 : ℝ) ≤ 2) hu
  have hu2 : 2 ≤ U^2 := hu.trans (by
    rw [sq]
    exact le_mul_of_one_le_right (zero_le_one.trans hu1) hu1)
  have ha := family.bounds.1.le.trans (le_max_left family.scale delta)
  have hb := max_le (family.bounds.2.trans hu2) hdelta
  have hcard : Fintype.card (PairedIndex digits degree Terms) =
      Fintype.card ((Fin (2 * (digits * degree) + 1) × Bool) × Terms) := by
    simp only [PairedIndex, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool,
      Fintype.card_fin]
    ring
  have hsave := (sampleNodes_budget (J := Terms) (L := digits * degree)
    (N := N) (a := max family.scale delta) (U := U) hl hj ha hu hb hn).trans_le
    (pathSaving U (t : ℝ) saving hu1 ht hs)
  refine ⟨family.scale * (log (Fintype.card ((Fin (2 * (digits * degree) + 1) × Bool) × Terms)) / log 2),
    (t : ℝ) * (∑ i : Fin (steps+1), edge i.val), mul_nonneg (Nat.cast_nonneg t)
    (Finset.sum_nonneg (fun i _ => he i)), ?_, rfl, le_rfl, ?_⟩
  · rw [hcard]
  · refine lt_of_le_of_lt (add_le_add (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (le_max_right family.scale delta)
        (div_nonneg (log_nonneg (by norm_num)) (log_nonneg (by norm_num))))) ?_) hsave
    apply mul_le_mul_of_nonneg_right (le_max_left _ _)
    exact div_nonneg (log_nonneg (by exact_mod_cast Fintype.card_pos)) (log_nonneg (by norm_num))

end Q484.Criterion
