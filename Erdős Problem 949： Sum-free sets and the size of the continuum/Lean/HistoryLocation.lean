import HistoryGraph

namespace E949.History
variable {ι : Type*}

/-- If every test is an old point, all test supports together lie on one
    branch. This handles I and non-new test points in II. -/
theorem old_tests (side : ι → Option Bool) (k : ι) (offset : Set ι)
    (tests : Set (ι → ℚ))
    (active : ∀ t ∈ tests, t k ≠ 0)
    (common : ∀ i, i ∉ offset → ∀ t ∈ tests, t i ≠ 0 → ∀ s ∈ tests, s i ≠ 0)
    (bound : side k = none → ∀ a ∈ offset, ∀ b ∈ offset, together (side a) (side b))
    (old : ∀ t ∈ tests, ∀ a b, t a ≠ 0 → t b ≠ 0 → together (side a) (side b)) :
    ∃ branch : Bool, ∀ t ∈ tests, ∀ i, t i ≠ 0 → together (side i) (some branch) := by
  by_cases left : ∃ t ∈ tests, ∃ i, t i ≠ 0 ∧ side i = some false
  · obtain ⟨u,hu,a,hua,ha⟩ := left
    refine ⟨false, ?_⟩
    intro v hv b hvb
    by_contra h
    have sep : ¬ together (side a) (side b) := by
      rw [ha]
      unfold together at *
      grind
    have root := shared_branch _ _ _ (old u hu a k hua (active u hu))
      (old v hv b k hvb (active v hv)) sep
    have ao : a ∈ offset := by
      by_contra hn
      exact sep (old v hv a b (common a hn u hu hua v hv) hvb)
    have bo : b ∈ offset := by
      by_contra hn
      exact sep (old u hu a b hua (common b hn v hv hvb u hu))
    exact sep (bound root a ao b bo)
  · refine ⟨true, ?_⟩
    intro t ht i hi
    have hn : side i ≠ some false := fun he => left ⟨t,ht,i,hi,he⟩
    cases h : side i with
    | none => exact Or.inl rfl
    | some b =>
      cases b with
      | false => exact False.elim (hn h)
      | true => exact Or.inr (Or.inr rfl)

/-- If all tests are the two newly inserted signs, their active coordinate
    has constant absolute value, contradicting the strict mass bound. -/
theorem not_all_new {p d t u : ι → ℚ} {k : ι} {c : ℚ}
    (pk : p k ≠ 0) (du : d k = c * p k) (uk : u k = p k)
    (positive : 0 < c) (strict : c < 1)
    (newD : d = t ∨ d = -t) (newU : u = t ∨ u = -t) : False := by
  have sign : d k = u k ∨ d k = -u k := by
    rcases newD with rfl | rfl <;> rcases newU with rfl | rfl <;> simp
  rw [du,uk] at sign
  rcases sign with hp | hn
  · have eq : c = 1 := mul_right_cancel₀ pk (hp.trans (one_mul _).symm)
    exact strict.ne eq
  · have eq : c = -1 := mul_right_cancel₀ pk (hn.trans (neg_one_mul _).symm)
    linarith

/-- The unequal multiplicities at the split coordinate and the fixed one
    contradict proportionality after folding a mixed point back to Y. -/
theorem split_contradiction {j k wj wk ratio : ℚ}
    (hj : j ≠ 0) (hk : k ≠ 0) (hr : ratio ≠ 0)
    (sj : wj = ratio * j) (sk : wk = 2 * ratio * k)
    (proportional : wj * k = wk * j) : False := by
  rw [sj, sk] at proportional
  exact (mul_ne_zero (mul_ne_zero hr hj) hk) (by linarith)

#print axioms old_tests
#print axioms not_all_new
#print axioms split_contradiction
end E949.History
