import Mathlib

/-! The loss in the passage to a rational hyperplane is polynomial,
uniform over all the nodes of a level. -/
namespace Q484.Main

theorem precision_loss {M ε a t s z p r d : ℝ}
    (hM : 1 ≤ M) (he : 0 ≤ ε) (hes : ε ≤ 1)
    (ha : 0 < a) (hai : 1 ≤ a * M)
    (ht : 0 ≤ t) (hs : 0 ≤ s) (hz : 0 ≤ z)
    (hp : 0 ≤ p) (hr : 0 ≤ r) (hd : 0 ≤ d)
    (ht' : t ≤ M) (hs' : s ≤ M) (hz' : z ≤ M)
    (hp' : p ≤ M) (hr' : r ≤ M) (hd' : d ≤ M) :
    (1 + p / a * (z + s * ε)) * (d * (t * ε + r * (s * ε))) ≤
      6 * M ^ 6 * ε := by
  have h0 : 0 ≤ M := by linarith
  have hdiv : p / a ≤ M ^ 2 := by
    rw [div_le_iff₀ ha]
    calc
      p ≤ M := hp'
      _ ≤ M * (a * M) := le_mul_of_one_le_right h0 hai
      _ = M ^ 2 * a := by ring
  have h₁ : 1 + p / a * (z + s * ε) ≤ 3 * M ^ 3 := by
    have hsz : z + s * ε ≤ 2 * M := by
      nlinarith [mul_le_mul hs' hes he h0]
    have hh := mul_le_mul hdiv hsz (by positivity) (sq_nonneg M)
    nlinarith [one_le_pow₀ hM (n := 3)]
  have h₂ : d * (t * ε + r * (s * ε)) ≤ 2 * M ^ 3 * ε := by
    have htM : t ≤ M ^ 2 := by nlinarith
    have hrs : r * s ≤ M ^ 2 := by
      rw [sq]
      exact mul_le_mul hr' hs' hs h0
    calc
      _ = d * ((t + r * s) * ε) := by ring
      _ ≤ M * ((M ^ 2 + M ^ 2) * ε) := by
        exact mul_le_mul hd' (mul_le_mul_of_nonneg_right (add_le_add htM hrs) he)
          (by positivity) h0
      _ = _ := by ring
  exact (mul_le_mul h₁ h₂ (by positivity) (by positivity)).trans_eq (by ring)

theorem anchor_loss {M ε a p s : ℝ} (hM : 1 ≤ M) (he : 0 ≤ ε)
    (hai : 1 ≤ a * M) (hs : 0 ≤ s) (hp' : p ≤ M) (hs' : s ≤ M)
    (hsmall : M ^ 3 * ε < 1) : p * (s * ε) < a := by
  have hm : 0 < M := by linarith
  apply lt_of_mul_lt_mul_right _ hm.le
  calc
    p * (s * ε) * M ≤ M * (M * ε) * M := by gcongr
    _ = M ^ 3 * ε := by ring
    _ < 1 := hsmall
    _ ≤ a * M := hai

end Q484.Main
