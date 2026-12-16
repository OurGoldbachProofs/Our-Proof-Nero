import Q484.Scales.CoordinateGrid
import Q484.Scales.PhysicalLimit
import Q484.Scales.Absorption

namespace Q484.Main
open Q484.Scales Filter

/-- The same polynomial grid exponent works for every fixed height exponent. -/
theorem jet_grid_size {m D : ℕ → ℕ} (scale : PaperScale m D)
    {k d : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (a b : ℝ) :
    ∀ᶠ i in atTop,
    let U := auxU k (m i)
    let steps := d^k * ⌈X (m i)^3⌉₊^k * gridS k (m i)
    let height := precision a (m i) (D i) * smoothR (m i)^(18*b)
    U^100*((0+1)*((steps+2)*⌊height⌋₊))+1 ≤ (m i)^4 := by
  have hk' : 0 < k := by omega
  filter_upwards [scale.coordinate_grid hk' (pow_pos hd k), scale.physical_limit hk',
    scale.precision_square a (18*b), scale.m_top.eventually (eventually_ge_atTop 2)]
    with i grid bounds square hm
  intro U steps height
  have hs : steps + 1 ≤ U := grid.2.2.2.2.2.1
  have hu : 1024 ≤ U := bounds.1
  have hm₁ : U^500 ≤ m i := bounds.2.1
  have hp : 0 ≤ height := by
    have hR := smoothR_pos (m i)
    unfold height precision
    positivity
  have hh : ⌊height⌋₊ ≤ (m i)^2 := by exact_mod_cast (Nat.floor_le hp).trans square
  have hs' : steps + 2 ≤ U^2 := by nlinarith
  have ht : U^100 * (steps+2) ≤ m i := by
    refine (Nat.mul_le_mul_left _ hs').trans ?_
    rw [← pow_add]
    exact (Nat.pow_le_pow_right (by omega : 0 < U) (by decide : 100+2 ≤ 500)).trans hm₁
  simp only [zero_add, one_mul, ← mul_assoc]
  apply grid_degree_succ hm
  exact (Nat.mul_le_mul ht hh).trans (le_of_eq (by ring))

end Q484.Main
#print axioms Q484.Main.jet_grid_size
