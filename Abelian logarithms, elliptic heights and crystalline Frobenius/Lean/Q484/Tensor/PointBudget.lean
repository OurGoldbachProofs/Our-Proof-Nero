import Q484.Tensor.WordScale

namespace Q484.Tensor

theorem point_word_bounds (m P : ℝ) (r : ℕ) (hm : 0 ≤ m)
    (h : m * ((r : ℝ) + 2) ≤ 10 * P) :
    let M := (2 : ℝ)^m
    let ε := (2 : ℝ)^(-(40 * P))
    M * M^(r+1) = (2 : ℝ)^(((r : ℝ) + 2) * m) ∧
    M * (ε * M^r) ≤ (2 : ℝ)^(-(30 * P)) := by
  intro M ε
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hp (k : ℕ) : M ^ k = (2 : ℝ) ^ (m * k) := by
    rw [Real.rpow_mul h2.le, Real.rpow_natCast]
  constructor
  · rw [hp]
    unfold M
    rw [← Real.rpow_add h2]
    congr 1
    push_cast
    ring
  · rw [hp]
    unfold M ε
    rw [← Real.rpow_add h2, ← Real.rpow_add h2]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith

-- WordMap supplies the word pair. The outer chain has exactly zs.length
-- stations followed by one endpoint and t tensor coordinates.
theorem point_budget {F K Z : Type*} [Field F] [NormedField K]
    (σ : F →+* K) (q : ℕ) (η : F) (m P : ℝ) (r : ℕ) (zs : List Z) (t : ℕ)
    (hm : 0 ≤ m) (hη : ‖σ η‖ ≤ (2 : ℝ)^P)
    (h : m * ((r : ℝ) + 2) *
      ((zs.length : ℝ) + (zs.length + 1 : ℝ) * t + 1) ≤ 10 * P) :
    let M := (2 : ℝ)^m
    let ε := (2 : ℝ)^(-(40 * P))
    let B := M * M^(r+1)
    ‖σ ((2 : F)^q * η)‖ *
      (M * (ε * M^r) * B^zs.length * (B^(zs.length+1))^t) ≤ ‖σ ((2 : F)^q)‖ := by
  have hnon : 0 ≤ m * ((r : ℝ) + 2) *
      ((zs.length : ℝ) + (zs.length + 1 : ℝ) * t) := by positivity
  have hbase : m * ((r : ℝ) + 2) ≤ 10 * P := by linarith
  have hP : 0 ≤ P := by linarith [show 0 ≤ m * ((r : ℝ) + 2) by positivity]
  obtain ⟨hb, he⟩ := point_word_bounds m P r hm hbase
  intro M ε B
  exact word_scale σ q η P (((r : ℝ) + 2) * m) (M * (ε * M^r)) B zs.length t
    hη he (by unfold B M; positivity) hb.le (by
      linarith [show 0 ≤ m * ((r : ℝ) + 2) by positivity])

end Q484.Tensor
