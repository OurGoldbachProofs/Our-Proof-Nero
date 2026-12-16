import Q484.JointCrystal.CurveBoxUnitParameter
import Q484.JointCrystal.CurveBoxShiftRows

namespace Q484.JointCrystal
open Filter Topology NormedSpace
set_option maxHeartbeats 3000000

theorem curveBoxMarkedRows {A E G J K V : Type} [Fintype J]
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
    (base : ∀ j, c (e z) j ≠ 0)
    (equiv : ∀ u j, c (e z + i u) j = c (e z) j * ((u j).toMul : K))
    (ha : ∀ j, IsIntegral ℚ_[p] (c P j / c (e z) j))
    (hu : ∀ j, ‖c P j / c (e z) j‖ = 1) :
    ∃ d : ℕ, 0 < d ∧ ∀ n : ℕ, d ∣ n → ∀ N : ℕ, ¬ p ∣ N →
      ∃ (R : E) (l : L), N • R = n • P ∧ N • l = n • z ∧
        (∀ k : ℕ, ((k • l : L) : V) = ((k : ℚ_[p])/(N : ℚ_[p])) • (n • (z : V))) ∧
        ∀ a, a ≠ 0 → ∀ (μ : J → Additive Kˣ) (k : ℕ) j,
          c (s a + i μ + k • R) j = ((μ j).toMul : K) *
            exp (((k : K)/(N : K)) * (n • curveBoxUnitLog p
              (c P j / c (e z) j) (ha j) (hu j))) * H a (k • l) j := by
  obtain ⟨u,h⟩ := (hex (P - e z)).mp (by rw [map_sub,hp,sub_self])
  have hP : P = e z + i u := by rw [h]; abel
  have ratio (j : J) : ((u j).toMul : K) = c P j / c (e z) j := by
    rw [hP,equiv,eq_div_iff (base j),mul_comm]
  have ia (j : J) : IsIntegral ℚ_[p] ((u j).toMul : K) := by
    rw [ratio]
    exact ha j
  have iu (j : J) : ‖((u j).toMul : K)‖ = 1 := by rw [ratio]; exact hu j
  obtain ⟨d,hd,build⟩ := curveBoxUnitParameter p L hL z u ia iu
  refine ⟨d,hd,?_⟩
  intro n hn N hN
  obtain ⟨l,r,hl,hr,coord,unit⟩ := build n hn N hN
  obtain ⟨hR,read⟩ := curveBoxShiftRows s e i c H he hc P z u hP N n r l hr hl
  refine ⟨e l + i r,l,hR,hl,coord,?_⟩
  intro a h μ k j
  have val := unit j k
  have eq : curveBoxUnitLog p ((u j).toMul : K) (ia j) (iu j) =
      curveBoxUnitLog p (c P j / c (e z) j) (ha j) (hu j) := by
    congr 1
    exact ratio j
  rw [eq] at val
  change (((r j).toMul ^ k : Kˣ) : K) = _ at val
  rw [Units.val_pow_eq_pow_val] at val
  rw [read a h μ k j,val]

end Q484.JointCrystal
