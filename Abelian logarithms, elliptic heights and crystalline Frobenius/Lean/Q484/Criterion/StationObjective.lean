import Q484.Spectral.StationNode

namespace Q484.Criterion

open Q484.Spectral Q484.Upper Real
open scoped Classical

variable {s : ℕ} {U : ℝ} {Γ : Type*} (F : StationFamily s U Γ)

noncomputable def stationObjective (d t : ℕ) : (ChainEntries s d t → ℝ) → ℝ :=
  planeValue (systemValue (imageSystem F.chain d t) d t) F.scale

theorem stationObjective_eq (d t : ℕ) (Y : ChainEntries s d t → ℝ) :
    stationObjective F d t Y = ⨆ b : planeImage F.chain d t,
      F.scale * (log ((imageSystem F.chain d t b).value (siteBasis s d t)
        (grouped s d t Y)) / log 2) := rfl

variable [Nonempty Γ]

set_option maxHeartbeats 2500000 in
theorem stationObjective_bounds (d t : ℕ)
    (hd : 0 < d) (hdU : log d / log 2 ≤ U) (ht : (t : ℝ) ≤ 2 * U ^ 100)
    (diag : F.diagonals d t) (atg : F.comparison d t) :
    twoErrorAt (identityPower s d t) (stationObjective F d t) F.scale F.scale ∧
    (t : ℝ) * ((∑ j ∈ Finset.range s, idealStation (U^20)⁻¹ (stationAbscissa s U (j+1))) +
      log d / log 2) ≤ stationObjective F d t (identityPower s d t) ∧
    0 ≤ stationObjective F d t (identityPower s d t) +
      F.scale * (log (Fintype.card (ChainEntries s d t)) / log 2) ∧
    stationObjective F d t (identityPower s d t) +
      F.scale * (log (Fintype.card (ChainEntries s d t)) / log 2) ≤ U^102 := by
  let node := F.node Unit 0 0 0 hd hdU ht diag atg
  refine ⟨node.atg, (Classical.choice node.ideal).bound node.ha, ?_⟩
  rw [log_chainEntries s d t hd]
  exact node.size

theorem stationObjective_smallness (d t : ℕ)
    (hd : 0 < d) (hdU : log d / log 2 ≤ U) (ht : (t : ℝ) ≤ 2 * U ^ 100)
    (diag : F.diagonals d t) (atg : F.comparison d t)
    {tol Dhalf : ℝ} (htol : 0 ≤ tol) (hD : 0 < Dhalf)
    (budget : ((3 / log 2) * tol + Dhalf⁻¹) * U^102 ≤ 1) :
    ((3 / log 2) * tol + Dhalf⁻¹) * (stationObjective F d t (identityPower s d t) +
      F.scale * (log (Fintype.card (ChainEntries s d t)) / log 2)) ≤ 1 := by
  have hlog : 0 < log 2 := Real.log_pos (by norm_num)
  exact (mul_le_mul_of_nonneg_left
    (stationObjective_bounds F d t hd hdU ht diag atg).2.2.2
    (by positivity : 0 ≤ (3 / log 2) * tol + Dhalf⁻¹)).trans budget

end Q484.Criterion
