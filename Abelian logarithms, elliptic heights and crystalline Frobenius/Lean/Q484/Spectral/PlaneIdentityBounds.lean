import Q484.Spectral.PlaneNonnegative
import Q484.Spectral.ATG

namespace Q484.Spectral
open Real
open scoped Classical

noncomputable section
local instance (priority := high) chainClassicalDecEq (s : ℕ) : DecidableEq (ChainSites s) := Classical.typeDecidableEq _

set_option maxHeartbeats 1200000 in
theorem planeIdentityBounds {s d t : ℕ} {Ω : Type*} [Nonempty Ω]
    (φ : Ω → ((∀ i, siteBasis s d t i) → ℂ) → ℝ)
    (ψ : Ω → ((∀ i, (∀ j, siteBasis s d t j) × siteBasis s d t i) → ℂ) → ℝ)
    (u : Ω → ((ChainSites s → Unit) → ℂ) → ℝ)
    (mono : ∀ ω (A : ∀ i, Matrix (siteBasis s d t i) ((∀ j, siteBasis s d t j) × siteBasis s d t i) ℂ) V,
      φ ω (contractSites A V) ≤ ψ ω V)
    (add : ∀ ω V, ψ ω (blockTensor V) = ∑ j, φ ω (V j))
    (embed : ∀ ω (A : ∀ i, Matrix (siteBasis s d t i) Unit ℂ) V,
      φ ω (contractSites A V) ≤ u ω V)
    (restrict : ∀ ω (A : ∀ i, Matrix Unit (siteBasis s d t i) ℂ) V,
      u ω (contractSites A V) ≤ φ ω V)
    (unit : ∀ ω (c : ℂ), c ≠ 0 → u ω (fun _ => c) = 1)
    (a : ℝ) (ha : 0 < a) (hd : 0 < d) (tol Dhalf : ℝ) (htol : 0 ≤ tol) (hD : 0 < Dhalf)
    (hsmall : ((3 / log 2) * tol + Dhalf⁻¹) *
      (2 * (a * (log (Fintype.card (ChainEntries s d t)) / log 2))) ≤ 1) :
    0 ≤ planeValue φ a (identityPower s d t) +
      a * (log (Fintype.card (ChainEntries s d t)) / log 2) ∧
    ((3 / log 2) * tol + Dhalf⁻¹) *
      (planeValue φ a (identityPower s d t) +
       a * (log (Fintype.card (ChainEntries s d t)) / log 2)) ≤ 1 := by
  have hn := groupedIdentityNonzero (s := s) (t := t) hd
  have hne : identityPower s d t ≠ 0 := by
    intro eq
    apply hn
    rw [eq]
    funext x
    simp [grouped]
  have h0 := planeValue_nonneg φ u restrict unit a ha (identityPower s d t) hne
  have hu : planeValue φ a (identityPower s d t) ≤
      a * (log (Fintype.card (ChainEntries s d t)) / log 2) := by
    unfold planeValue
    apply ciSup_le
    intro ω
    apply mul_le_mul_of_nonneg_left _ ha.le
    apply div_le_div_of_nonneg_right _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
    have h1 := ordinary_one_le (S := ChainSites s) (d := siteBasis s d t) _ hn (φ ω) (u ω) (restrict ω) (unit ω)
    apply Real.log_le_log (zero_lt_one.trans_le h1)
    rw [Fintype.card_congr (groupLegs s d t)]
    exact spectrum_card_bound (S := ChainSites s) (d := siteBasis s d t) (.inl 0) _ (φ ω) (ψ ω) (u ω) (mono ω) (add ω)
      (embed ω) (unit ω 1 one_ne_zero)
  refine ⟨add_nonneg h0 (h0.trans hu), le_trans ?_ hsmall⟩
  have hlog : 0 < log 2 := Real.log_pos (by norm_num)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [two_mul]
  exact add_le_add hu le_rfl

end
end Q484.Spectral





