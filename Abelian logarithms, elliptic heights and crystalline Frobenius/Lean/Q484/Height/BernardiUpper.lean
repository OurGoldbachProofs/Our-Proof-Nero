import Q484.Height.BernardiBranchMap
import Q484.Height.BernardiLogValue
import Q484.Height.BernardiHeightMap
import Q484.Height.BernardiSumMap

namespace Q484.Height
open Filter Topology PowerSeries Q484.Mixed Q484.Signed
open scoped Classical

noncomputable def bernardiUpperLog {K : Type} [Field K]
    (g : Kˣ →* Multiplicative K) (x : K) : K :=
  if h : x = 0 then 0 else (g (Units.mk0 x h)).toAdd

variable (p : ℕ) [Fact p.Prime] (K : Type) [NontriviallyNormedField K]
    [NormedAlgebra ℚ_[p] K] [CharZero K] [CompleteSpace K]
    (f : ℚ_[p]ˣ →* Multiplicative ℚ_[p]) (g : Kˣ →* Multiplicative K)
    (hf : NormalizedLog p (RingHom.id ℚ_[p]) f)
    (hg : NormalizedLog p (RingHom.id K) g)

include hf hg in
theorem bernardi_upper_log_eq (y : ℚ_[p]) :
    algebraMap ℚ_[p] K (bernardiLogValue f y) = bernardiUpperLog g (algebraMap ℚ_[p] K y) := by
  by_cases hy : y = 0
  · simp [hy,bernardiLogValue,bernardiUpperLog]
  have hm : algebraMap ℚ_[p] K y ≠ 0 := by simpa using hy
  rw [bernardiLogValue,dite_eq_right hy,bernardiUpperLog,dite_eq_right hm]
  rw [bernardi_branch_map p K f g hf hg (Units.mk0 y hy)]
  have e : Units.map (algebraMap ℚ_[p] K).toMonoidHom (Units.mk0 y hy) =
      Units.mk0 (algebraMap ℚ_[p] K y) hm := by
    apply Units.ext
    rfl
  rw [e]

include hf hg in
theorem bernardi_upper {G E : Type*} [AddCommGroup G] [AddCommGroup E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [CompactSpace E]
    [T2Space E] [TotallyDisconnectedSpace E]
    (loc : G →+ E) (z : G →+ ℚ_[p]) (hz : Tendsto z (comap loc (𝓝 0)) (𝓝 0))
    {W : WeierstrassCurve ℚ_[p]} {P : PowerSeries ℚ_[p]} (d : SigmaFormalChart W P)
    (h1 : W.a₁ = 0) (h3 : W.a₃ = 0) (x : G → ℚ) {h : G → ℚ_[p]}
    (hh : BernardiNormalized (bernardiHeight (bernardiLogValue f) x
      (fun A => bernardiSum P (z A))) h) :
    BernardiNormalized (bernardiHeight (bernardiUpperLog g) x (fun A =>
      bernardiSum (PowerSeries.map (algebraMap ℚ_[p] K) P) (algebraMap ℚ_[p] K (z A))))
      (fun A => algebraMap ℚ_[p] K (h A)) := by
  refine bernardi_normalized_map (algebraMap ℚ_[p] K) loc _ _ ?_ hh
  filter_upwards [hz.eventually (bernardi_disc_values p d h1 h3)] with A ha
  apply bernardi_height_map _ _ _ (bernardi_upper_log_eq p K f g hf hg)
  intro _
  by_cases hn : z A = 0
  · have zero_sum {F : Type} [NormedField F] [CharZero F] (R : PowerSeries F) :
        bernardiSum R 0 = coeff 0 (bernardiSeries R) := by
      unfold bernardiSum
      rw [tsum_eq_single 0]
      · simp
      · intro i hi
        simp [zero_pow hi]
    rw [hn,map_zero,zero_sum,zero_sum,← bernardiSeries_map,coeff_map]
  exact (bernardi_sum_map K (ha hn).2.1).symm

end Q484.Height
