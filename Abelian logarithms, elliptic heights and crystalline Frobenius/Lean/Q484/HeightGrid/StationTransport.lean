import Q484.Criterion.StationObjective

namespace Q484.HeightGrid
open Q484.Criterion Q484.Spectral Q484.Upper

theorem comparison_transport {ι κ : Type} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (Y : ι → ℝ) (P : (κ → ℝ) → ℝ) (a δ : ℝ)
    (cmp : twoErrorAt (Y ∘ e.symm) P a δ) :
    twoErrorAt Y (fun Z => P (Z ∘ e.symm)) a δ := by
  have norm_eq (X : ι → ℝ) : frob (X ∘ e.symm) = frob X := by
    unfold frob
    exact congrArg Real.sqrt (e.symm.sum_comp (fun i => (X i)^2))
  intro Z G b q hq hz hZ hG
  have hn : Z ∘ e.symm ≠ 0 := by
    intro he
    apply hz
    funext i
    simpa using congrFun he (e i)
  have hc := cmp (Z ∘ e.symm) (G ∘ e.symm) b q hq hn
    (fun i => hZ (e.symm i)) (fun i => hG (e.symm i))
  rw [show (Y ∘ e.symm) - (Z ∘ e.symm) - (G ∘ e.symm) =
    (Y - Z - G) ∘ e.symm from rfl, norm_eq, norm_eq, Fintype.card_congr e.symm] at hc
  exact hc

theorem station_transport {ι : Type} [Fintype ι] {s d t : ℕ} {U : ℝ}
    {Γ : Type*} [Nonempty Γ] (family : StationFamily s U Γ)
    (e : ι ≃ ChainEntries s d t) (Y : ι → ℝ)
    (hY : Y ∘ e.symm = identityPower s d t)
    (hd : 0 < d) (hdU : Real.log d / Real.log 2 ≤ U)
    (ht : 0 < t) (htU : (t : ℝ) ≤ 2 * U ^ 100)
    (diag : family.diagonals d t) (atg : family.comparison d t)
    {tol Dhalf : ℝ} (htol : 0 ≤ tol) (hD : 0 < Dhalf)
    (budget : ((3 / Real.log 2) * tol + Dhalf⁻¹) * U^102 ≤ 1) :
    let P := fun Z : ι → ℝ => stationObjective family d t (Z ∘ e.symm)
    ∃ ideal : ℝ, twoErrorAt Y P family.scale family.scale ∧
      ((∑ j ∈ Finset.range s, idealStation (U^20)⁻¹ (stationAbscissa s U (j+1))) +
        Real.log d / Real.log 2) ≤ ideal ∧
      P Y = t * ideal ∧
      0 ≤ t * ideal + family.scale * (Real.log (Fintype.card ι) / Real.log 2) ∧
      ((3 / Real.log 2) * tol + Dhalf⁻¹) *
        (t * ideal + family.scale * (Real.log (Fintype.card ι) / Real.log 2)) ≤ 1 := by
  intro P
  obtain ⟨cmp, lo, size, _⟩ := stationObjective_bounds family d t hd hdU htU diag atg
  have small := stationObjective_smallness family d t hd hdU htU diag atg htol hD budget
  have ht' : 0 < (t : ℝ) := by exact_mod_cast ht
  have eq : P Y = stationObjective family d t (identityPower s d t) := congrArg (stationObjective family d t) hY
  refine ⟨P Y / t, comparison_transport e Y (stationObjective family d t) family.scale family.scale (by rw [hY]; exact cmp), ?_, ?_, ?_⟩
  · rw [eq, le_div_iff₀ ht', mul_comm]
    exact lo
  · exact (mul_div_cancel₀ (P Y) ht'.ne').symm
  · rw [mul_div_cancel₀ _ ht'.ne', eq, Fintype.card_congr e]
    exact ⟨size, small⟩

end Q484.HeightGrid

