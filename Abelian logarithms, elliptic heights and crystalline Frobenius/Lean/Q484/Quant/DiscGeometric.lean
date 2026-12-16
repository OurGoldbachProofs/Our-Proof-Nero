import Q484.Spectral.NetworkSaving
import Q484.Spectral.StationAbscissa
import Q484.Upper.Ideal

namespace Q484.Quant
open Q484.Spectral Q484.Upper Real Finset

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

/-- All geometric inputs for the local station comparison on the actual partition. -/
theorem disc_geometric {s d t : ℕ} {Ω : Type} {φ : Ω → SiteTensor s d t → ℝ}
    {a U : ℝ} (I : IdealEdges φ a U (stationAbscissa s U))
    (ha : 0 < a) (ht : 0 < t) (hs : 0 < s) (hu : 8 ≤ U) (hsU : (s : ℝ) ≤ U)
    (C H : ℝ) :
    let x := stationAbscissa s U
    let cost := edgeExpense s x U C H
    let u := stationProjection x s
    let len := stationLength x (U ^ 20)⁻¹ s
    let γ := (sqrt (1 + 4 * ((U ^ 20)⁻¹)^2) - 1) / 2
    let ε := (U ^ 100)⁻¹
    let δ := 4 * γ * (U ^ 3)⁻¹ * s
    let ideal := planeValue φ a (identityPower s d t) / t
    (∀ i ∈ range (s+1), cost i ≤ u i * C + len i * H + len i * ε) ∧
    (∑ i ∈ range (s+1), u i) = 1 ∧
    (∑ i ∈ range (s+1), len i) = 1 + 2 * γ ∧
    0 ≤ γ ∧
    (1 + γ) * s + log d / log 2 - δ ≤ ideal ∧
    ε + (1 + 2 * γ) * ε + δ ≤ γ / 2 ∧
    planeValue φ a (identityPower s d t) = (t : ℝ) * ideal ∧
    (∑ i : Fin (s+1), cost i.val) = ∑ i ∈ range (s+1), cost i := by
  intro x cost u len γ ε δ ideal
  obtain ⟨h0,hend,hx,_,hmono⟩ := stationAbscissa_bounds hs hu hsU
  have hg : γ = (sqrt (1 + 4 * ((U ^ 20)⁻¹)^2) - 1) / 2 := rfl
  obtain ⟨hγ,hslack⟩ := stationSlack hu hsU hg
  have ht' : 0 < (t : ℝ) := by exact_mod_cast ht
  refine ⟨fun _ _ => le_rfl, stationProjectionSum x s h0,
    stationLengthSum x s _ γ h0 hend hmono hg, hγ, ?_, hslack, ?_, ?_⟩
  · refine (idealStationSum x s _ γ (log d / log 2) _ hg hx).trans ?_
    apply (le_div_iff₀ ht').mpr
    rw [mul_comm]
    exact I.bound ha
  · unfold ideal
    rw [mul_div_cancel₀ _ ht'.ne']
  · exact Fin.sum_univ_eq_sum_range cost (s+1)

end Q484.Quant
