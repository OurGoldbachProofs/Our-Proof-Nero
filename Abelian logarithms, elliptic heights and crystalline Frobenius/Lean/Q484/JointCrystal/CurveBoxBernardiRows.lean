import Q484.JointCrystal.CurveBoxSigmaRows
import Q484.JointCrystal.CurveBoxBernardiLog
import Q484.JointCrystal.CurveBoxMarkedLog
import Q484.JointCrystal.CurveBoxShiftRows

namespace Q484.JointCrystal
open Filter Topology NormedSpace
set_option maxHeartbeats 3000000

open Q484.Mixed Q484.Height
theorem curveBoxBernardiRows {A E G J K V : Type} [Fintype J]
    [AddCommGroup A] [AddCommGroup E] [AddCommGroup G]
    [NontriviallyNormedField K] [CharZero K] [CompleteSpace K] [IsUltrametricDist K]
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    [NormedAddCommGroup V] [NormedSpace ℚ_[p] V] (L : AddSubgroup V)
    (hL : (L : Set V) ∈ 𝓝 (0 : V))
    (s : A →+ E) (e : L →+ E) (i : (J → Additive Kˣ) →+ E)
    (c : E → J → K) (H : A → L → J → K)
    (he : ∀ a, a ≠ 0 → ∀ z t j, c (s a + e z + i t) j =
      c (s a + e z) j * ((t j).toMul : K))
    (hc : ∀ a, a ≠ 0 → ∀ z j, c (s a + e z) j = H a z j)
    (π : E →+ G) (hex : ∀ y, π y = 0 ↔ ∃ t, i t = y)
    (P : E) (z : L) (hp : π P = π (e z))
    (equiv : ∀ u j, c (e z + i u) j = c (e z) j * ((u j).toMul : K))
    (di σi : K) (dj ds σj σs localParam correction : J → K)
    (hi : di ≠ 0) (hj : ∀ j, dj j ≠ 0) (hsum : ∀ j, ds j ≠ 0)
    (hs : ∀ j, localParam j ≠ 0)
    (ni : ‖di‖ = ‖σi‖) (nj : ∀ j, ‖dj j‖ = ‖σj j‖) (nsum : ∀ j, ‖ds j‖ = ‖σs j‖)
    (hy : ∀ j, c P j = localParam j * ds j / (di * dj j))
    (hH : ∀ j, c (e z) j = localParam j * σs j / (σi * σj j) * exp (-correction j))
    (hg : ∀ j, ‖correction j‖ₑ < (expSeries K K).radius)
    (f : ℚ_[p]ˣ →* Multiplicative ℚ_[p]) (hf : NormalizedLog p (RingHom.id ℚ_[p]) f)
    (ratio shift : J → ℚ_[p])
    (hr : ∀ j, ds j * σi * σj j / (di * dj j * σs j) = algebraMap ℚ_[p] K (ratio j))
    (ht : ∀ j, correction j = algebraMap ℚ_[p] K (shift j))
    (hball : ∀ j, shift j ∈ Metric.eball (0 : ℚ_[p]) (expSeries ℚ_[p] ℚ_[p]).radius) :
    ∃ d : ℕ, 0 < d ∧ ∀ n : ℕ, d ∣ n → ∀ N : ℕ, ¬ p ∣ N →
      ∃ (R : E) (l : L), N • R = n • P ∧ N • l = n • z ∧
        (∀ k : ℕ, ((k • l : L) : V) = ((k : ℚ_[p])/(N : ℚ_[p])) • (n • (z : V))) ∧
        ∀ a, a ≠ 0 → ∀ (μ : J → Additive Kˣ) (k : ℕ) j,
          c (s a + i μ + k • R) j = ((μ j).toMul : K) *
            exp (((k : K)/(N : K)) * (n • algebraMap ℚ_[p] K
              (bernardiLogValue f (ratio j) + shift j))) * H a (k • l) j := by
  have ha (j : J) : IsIntegral ℚ_[p] (ds j * σi * σj j / (di * dj j * σs j)) := by
    rw [hr]
    exact isIntegral_algebraMap
  have hm (j : J) : IsIntegral ℚ_[p] (exp (correction j)) := by
    rw [ht,← algebraMap_exp_comm_of_mem_ball _ (hball j)]
    exact isIntegral_algebraMap
  obtain ⟨hu,d,hd,make⟩ := curveBoxSigmaRows p L hL s e i c H he hc π hex P z hp equiv
    di σi dj ds σj σs localParam correction hi hj hsum hs ni nj nsum hy hH hg ha hm
  refine ⟨d,hd,?_⟩
  intro n hn N hN
  obtain ⟨R,l,hR,hl,coord,read⟩ := make n hn N hN
  refine ⟨R,l,hR,hl,coord,?_⟩
  intro a h μ k j
  have eq : curveBoxUnitLog p _ (ha j) (hu j) =
      algebraMap ℚ_[p] K (bernardiLogValue f (ratio j)) := by
    have U : ‖algebraMap ℚ_[p] K (ratio j)‖ = 1 := (hr j) ▸ hu j
    rw [← curveBoxBernardiLog p K f hf _ U isIntegral_algebraMap]
    congr 1
    exact hr j
  rw [read a h μ k j,eq,ht,map_add]

end Q484.JointCrystal

