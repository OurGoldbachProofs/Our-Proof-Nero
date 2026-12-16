import Q484.JointCrystal.CurveBoxUnitParameter
import Q484.JointCrystal.CurveBoxShiftRows

namespace Q484.JointCrystal
open Filter Topology NormedSpace
set_option maxHeartbeats 3000000

theorem curveBoxUnitRows {A E G J K V : Type} [Fintype J]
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
    (nz : ∀ a, a ≠ 0 → ∀ z j, H a z j ≠ 0)
    (P : E) (z : L) (hp : π P = π (e z)) (a₀ : A) (ha₀ : a₀ ≠ 0)
    (ha : ∀ j, IsIntegral ℚ_[p] (c (s a₀ + P) j / H a₀ z j))
    (hu : ∀ j, ‖c (s a₀ + P) j / H a₀ z j‖ = 1) :
    ∃ d : ℕ, 0 < d ∧ ∀ n : ℕ, d ∣ n → ∀ N : ℕ, ¬ p ∣ N →
      ∃ (R : E) (l : L), N • R = n • P ∧ N • l = n • z ∧
        (∀ k : ℕ, ((k • l : L) : V) = ((k : ℚ_[p])/(N : ℚ_[p])) • (n • (z : V))) ∧
        ∀ a, a ≠ 0 → ∀ (μ : J → Additive Kˣ) (k : ℕ) j,
          c (s a + i μ + k • R) j = ((μ j).toMul : K) *
            exp (((k : K)/(N : K)) * (n • curveBoxUnitLog p
              (c (s a₀ + P) j / H a₀ z j) (ha j) (hu j))) * H a (k • l) j := by
  obtain ⟨u,hP,ratio⟩ := curveBoxShiftUnit s e i c H he hc π hex nz P z hp
  have ia (j : J) : IsIntegral ℚ_[p] ((u j).toMul : K) := by
    rw [ratio a₀ ha₀]
    exact ha j
  have iu (j : J) : ‖((u j).toMul : K)‖ = 1 := by rw [ratio a₀ ha₀]; exact hu j
  obtain ⟨d,hd,build⟩ := curveBoxUnitParameter p L hL z u ia iu
  refine ⟨d,hd,?_⟩
  intro n hn N hN
  obtain ⟨l,r,hl,hr,coord,unit⟩ := build n hn N hN
  obtain ⟨hR,read⟩ := curveBoxShiftRows s e i c H he hc P z u hP N n r l hr hl
  refine ⟨e l + i r,l,hR,hl,coord,?_⟩
  intro a h μ k j
  have val := unit j k
  have eq : curveBoxUnitLog p ((u j).toMul : K) (ia j) (iu j) =
      curveBoxUnitLog p (c (s a₀ + P) j / H a₀ z j) (ha j) (hu j) := by
    congr 1
    exact ratio a₀ ha₀ j
  rw [eq] at val
  change (((r j).toMul ^ k : Kˣ) : K) = _ at val
  rw [Units.val_pow_eq_pow_val] at val
  rw [read a h μ k j,val]

end Q484.JointCrystal
