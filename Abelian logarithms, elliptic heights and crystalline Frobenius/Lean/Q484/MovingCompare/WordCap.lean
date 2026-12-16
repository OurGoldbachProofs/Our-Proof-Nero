import Mathlib

namespace Q484.MovingCompare
set_option maxRecDepth 4096

theorem word_cap {X : ℕ} {B R : ℝ} (hr : 0 < R) (hb : 0 ≤ B) :
    let q := ⌊(X:ℝ)*B/R^30⌋₊
    (q:ℝ)*R^30 ≤ X*B ∧
    ∀ t : ℕ, (t:ℝ)*R^30 ≤ X*B → t ≤ q := by
  intro q
  constructor
  · exact (le_div_iff₀ (by positivity : 0 < R^30)).mp (Nat.floor_le (by positivity))
  · intro t ht
    exact Nat.le_floor ((le_div_iff₀ (by positivity : 0 < R^30)).mpr ht)

end Q484.MovingCompare
