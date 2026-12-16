import Q484.Main.SelectedSequence
import Q484.Scales.Height

namespace Q484.Scales

open Q484.Main Q484.Stopping Q484.Readout Filter Asymptotics
open scoped Classical

variable {κ : Type} [Fintype κ]

def basisBounds (F : Set (κ → ℤ)) : Set ℕ :=
  {H | ∃ m : ℕ, ∃ B : Module.Basis (Fin m) ℤ (integralSolutions F),
    ∀ i y, |(B i : κ → ℤ) y| ≤ (H : ℤ)}

noncomputable def leastBasisHeight (F : Set (κ → ℤ)) : ℕ := sInf (basisBounds F)

theorem leastBasisHeight_spec {F : Set (κ → ℤ)} {H : ℕ} (h : H ∈ basisBounds F) :
    leastBasisHeight F ∈ basisBounds F ∧ leastBasisHeight F ≤ H :=
  ⟨Nat.sInf_mem ⟨H, h⟩, Nat.sInf_le h⟩

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {k : ℕ} {τ : ℂ} {U : Matrix ι ι ℂ} {v : ι → ℂ} {p b d : ℕ}

theorem selected_leastBasisHeight {r j q : ℕ} (h : SelectedAt k τ U v p b d r j q) :
    let F := stageSystem k τ U v d (level b d) (cutoff b) r j
    leastBasisHeight F ∈ basisBounds F ∧ leastBasisHeight F ≤ 2 ^ count b r j := by
  obtain ⟨_, _, m, B, hB, _⟩ := h.basis
  apply leastBasisHeight_spec
  exact ⟨m, B, by push_cast; exact hB⟩

theorem leastBasisHeight_littleO {j q : ℕ → ℕ} (hb : 0 < b)
    (h : ∀ᶠ r in atTop, SelectedAt k τ U v p b d r (j r) (q r)) :
    (fun r => Real.log (leastBasisHeight
      (stageSystem k τ U v d (level b d) (cutoff b) r (j r)) : ℝ)) =o[atTop]
      (fun r => Real.log (degree b r (j r) : ℝ)) := by
  have hj : ∀ᶠ r in atTop, j r < d := h.mono fun _ hr => hr.stage
  refine isLittleO_iff.mpr fun ε hε => ?_
  filter_upwards [h, (height_littleO hb hj).def hε] with r hr he
  refine le_trans ?_ he
  generalize hH : leastBasisHeight
    (stageSystem k τ U v d (level b d) (cutoff b) r (j r)) = H
  have hle := (selected_leastBasisHeight hr).2
  rw [hH] at hle
  by_cases hz : H = 0
  · rw [hz, Nat.cast_zero, Real.log_zero, norm_zero]
    exact norm_nonneg _
  have hp : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hz)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hp), Real.norm_eq_abs]
  exact (Real.log_le_log (zero_lt_one.trans_le hp) (by exact_mod_cast hle)).trans
    (le_abs_self _)

end Q484.Scales
