import Q484.Stopping.PhysicalStationScale
import Q484.Spectral.PlanarInput
import Q484.Scales.ULimit
import Q484.MovingCompare.OrbitRegisterSlice

namespace Q484.Stopping
open Q484.Spectral Q484.Smooth Q484.Scales Q484.Main Q484.MovingCompare Real Filter
open scoped Classical
set_option maxHeartbeats 2500000

theorem physical_station {Γ : Type} (P : PlanarInput Γ) {H m₀ N s₀ U : ℕ}
    [Nonempty (sliceData H m₀ N s₀)] (hu : 40 ≤ U) (hs : 0 < m₀*s₀)
    (hsize : H*N^m₀ ≤ 2^(U/2)) :
    ∃ family : StationFamily (m₀*s₀) (U:ℝ) Γ,
      0 < U^100 ∧
      log (Fintype.card (sliceData H m₀ N s₀)) / log 2 ≤ (U:ℝ) ∧
      (U:ℝ)^100 ≤ ((U^100:ℕ):ℝ) ∧ ((U^100:ℕ):ℝ) ≤ 2 * (U:ℝ)^100 ∧
      family.diagonals (Fintype.card (sliceData H m₀ N s₀)) (U^100) ∧
      family.comparison (Fintype.card (sliceData H m₀ N s₀)) (U^100) ∧
      (∀ p q r v, cartesianLength q r ≤ family.Δ {p,q,r,v}) ∧
      (∀ p q r v, family.Δ {p,q,r,v} ≤
        cartesianLength p q + cartesianLength q r + cartesianLength r v) ∧
      family.localExtension ∧ family.wireValues := by
  obtain ⟨_,hsteps,hdU⟩ := physical_station_scale (U := U) (s₀ := s₀) hsize
  letI := P.inhabitedSystems
  let family := P.stations hs (show 40 ≤ (U:ℝ) by exact_mod_cast hu)
    (show ((m₀*s₀:ℕ):ℝ) ≤ (U:ℝ) by exact_mod_cast hsteps)
  have hd : 0 < Fintype.card (sliceData H m₀ N s₀) := Fintype.card_pos
  refine ⟨family, pow_pos (by omega) _, hdU, ?_, ?_,
    family.diagonals_of_whole P.shared _ _, family.comparison_of_whole P.comparison hd _,
    P.lower, P.tree, family.localExtension_of_supportLaw P.support,
    family.wireValues_of_allWires P.binary⟩
  · rw [Nat.cast_pow]
  · rw [Nat.cast_pow]
    exact le_mul_of_one_le_left (by positivity) (by norm_num)

theorem physical_station_parameters {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    ∀ᶠ i in atTop,
    let m₀ := (Fintype.card (Fin 1 × Letter (Fin n)))^k * ⌈(X (seq i))^3⌉₊^k
    let s₀ := gridS k (seq i)
    40 ≤ auxU k (seq i) ∧ 0 < m₀*s₀ := by
  filter_upwards [((U_top (k := k) (by omega)).comp scale.m_top).eventually
    (eventually_ge_atTop 40), eventual_orbit_register_slice scale hk n] with i hu hs
  exact ⟨hu,hs.1⟩

end Q484.Stopping
#print axioms Q484.Stopping.physical_station
#print axioms Q484.Stopping.physical_station_parameters
