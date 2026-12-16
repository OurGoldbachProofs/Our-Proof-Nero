import Q484.Upper.TowerAlphabet
import Q484.Corners.SubboxParameters

namespace Q484.Upper
open Q484.Smooth Q484.Corners Q484.Scales Filter

theorem towerAlphabetBudget {m D : ℕ → ℕ} (h : PaperScale m D) {k : ℕ} (hk : 2 ≤ k)
    {a : ℝ} (ha : 0 < a) (C z : ℝ) :
    ∀ᶠ i in atTop,
      let R := smoothR (m i)
      let side := ⌊(m i:ℝ)*(D i:ℝ)^(2*a)*R^C⌋₊
      0 < side ∧ side ≤ (m i)^k ∧ (side:ℝ) ≤ (m i:ℝ)*(D i:ℝ)^(2*a)*R^C ∧
      ∀ {T : Type} {r : ℕ} (slot : T → Fin k ↪ Fin r), (r:ℝ) ≤ R^z →
      (∀ l j, ‖(towerShift slot (m i) l j : ℂ)‖ ≤ m i) ∧
      (∀ l, 2 * ⌈R⌉₊^3 * (5 * ∑ j, (towerShift slot (m i) l j).natAbs) ≤ side) := by
  filter_upwards [subbox_parameters h hk ha C z 0,
    h.D_top.eventually (eventually_ge_atTop 1)] with i hp hD
  intro R side
  obtain ⟨hp₀,hp₁,hp₂,hp₃⟩ := hp
  refine ⟨hp₀,hp₁,hp₂,?_⟩
  intro T r slot hr
  constructor
  · intro l j
    simpa only [Complex.norm_intCast, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast] using
      (show ((towerShift slot (m i) l j).natAbs:ℝ) ≤ m i from
        Nat.cast_le.mpr (towerShift_bound slot (m i) l j))
  · intro l
    apply hp₃ _ hr
    intro j
    rw [Real.rpow_zero, mul_one]
    have hd : (1:ℝ) ≤ D i := by exact_mod_cast hD
    exact (Nat.cast_le.mpr (towerShift_bound slot (m i) l j)).trans
      (le_mul_of_one_le_right (Nat.cast_nonneg _) (Real.one_le_rpow hd ha.le))

end Q484.Upper
