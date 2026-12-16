import Q484.JointCrystal.CurveBoxMarkedRows
import Q484.JointCrystal.CurveBoxMarkedLog
import Q484.JointCrystal.CurveBoxShiftRows

namespace Q484.JointCrystal
open Filter Topology NormedSpace
set_option maxHeartbeats 3000000

theorem curveBoxSigmaRows {A E G J K V : Type} [Fintype J]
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
    (ha : ∀ j, IsIntegral ℚ_[p] (ds j * σi * σj j / (di * dj j * σs j)))
    (hexp : ∀ j, IsIntegral ℚ_[p] (exp (correction j))) :
    ∃ (hu : ∀ j, ‖ds j * σi * σj j / (di * dj j * σs j)‖ = 1) (d : ℕ),
      0 < d ∧ ∀ n : ℕ, d ∣ n → ∀ N : ℕ, ¬ p ∣ N →
      ∃ (R : E) (l : L), N • R = n • P ∧ N • l = n • z ∧
        (∀ k : ℕ, ((k • l : L) : V) = ((k : ℚ_[p])/(N : ℚ_[p])) • (n • (z : V))) ∧
        ∀ a, a ≠ 0 → ∀ (μ : J → Additive Kˣ) (k : ℕ) j,
          c (s a + i μ + k • R) j = ((μ j).toMul : K) *
            exp (((k : K)/(N : K)) * (n • (curveBoxUnitLog p
              (ds j * σi * σj j / (di * dj j * σs j)) (ha j) (hu j) + correction j))) *
              H a (k • l) j := by
  choose int unit ratio logeq using fun j =>
    curveBoxMarkedLog p di (dj j) (ds j) σi (σj j) (σs j) (localParam j)
      (correction j) (c P j) (c (e z) j) hi (hj j) (hsum j) (hs j) ni (nj j) (nsum j)
      (hy j) (hH j) (hg j) (ha j) (hexp j)
  have base (j : J) : c (e z) j ≠ 0 := by
    intro bad
    have h := unit j
    rw [bad,div_zero,norm_zero] at h
    exact zero_ne_one h
  obtain ⟨d,hd,make⟩ := curveBoxMarkedRows p L hL s e i c H he hc π hex P z hp base equiv int unit
  refine ⟨ratio,d,hd,?_⟩
  intro n hn N hN
  obtain ⟨R,l,hR,hl,coord,read⟩ := make n hn N hN
  refine ⟨R,l,hR,hl,coord,?_⟩
  intro a h μ k j
  rw [read a h μ k j,logeq j]

end Q484.JointCrystal
