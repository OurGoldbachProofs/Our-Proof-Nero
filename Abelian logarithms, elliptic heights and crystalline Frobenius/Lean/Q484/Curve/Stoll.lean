import Mathlib

namespace Q484.Curve

/- §12, lines 4292–4300. The point cover is the output of GGK Thm 1.1
after exclusion of positive-dimensional translates. The fibre witnesses
are supports of hyperplane pullbacks, with multiplicities. -/
theorem stollBound {X Y : Type*} (projection : X → Y) (hits : Set X)
    (points : Finset Y) (support : Y → Finset X) (order : Y → X → ℕ)
    (degree rank homRank : ℕ) (c : ℝ) (hc : 1 ≤ c) (hr : rank ≤ homRank)
    (ggk : (points.card : ℝ) ≤ c ^ (1 + rank))
    (cover : ∀ x ∈ hits, projection x ∈ points)
    (pullback : ∀ x ∈ hits, x ∈ support (projection x))
    (positive : ∀ y ∈ points, ∀ x ∈ support y, 1 ≤ order y x)
    (total : ∀ y ∈ points, ∑ x ∈ support y, order y x = degree) :
    hits.Finite ∧ (hits.ncard : ℝ) ≤ degree * c ^ (1 + homRank) := by
  classical
  have fibre : ∀ y ∈ points, (support y).card ≤ degree := by
    intro y hy
    calc
      _ = ∑ _x ∈ support y, (1 : ℕ) := by simp
      _ ≤ ∑ x ∈ support y, order y x := Finset.sum_le_sum (positive y hy)
      _ = degree := total y hy
  have sub : hits ⊆ (↑(points.biUnion support) : Set X) := by
    intro x hx
    exact Finset.mem_biUnion.mpr ⟨projection x, cover x hx, pullback x hx⟩
  refine ⟨(Finset.finite_toSet _).subset sub, ?_⟩
  have count : hits.ncard ≤ degree * points.card := by
    calc
      _ ≤ (↑(points.biUnion support) : Set X).ncard :=
        Set.ncard_le_ncard sub (Finset.finite_toSet _)
      _ = (points.biUnion support).card := by
        generalize points.biUnion support = s
        simp
      _ ≤ ∑ y ∈ points, (support y).card := Finset.card_biUnion_le
      _ ≤ ∑ _y ∈ points, degree := Finset.sum_le_sum fibre
      _ = degree * points.card := by simp [mul_comm]
  calc
    _ ≤ (degree : ℝ) * points.card := by exact_mod_cast count
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (ggk.trans (pow_le_pow_right₀ hc (Nat.add_le_add_left hr 1))) (by positivity)

/- Lines 4302ff. When the projected curve fills the elliptic quotient,
each torsion point lifts to a hit by saturation under the kernel. -/
theorem stollThreshold {X Y : Type*} (projection : X → Y) (hits : Set X)
    (torsion : Set Y) (infinite : torsion.Infinite)
    (fills : Function.Surjective projection)
    (saturated : ∀ x, projection x ∈ torsion → x ∈ hits) :
    hits.Infinite := by
  intro finite
  apply infinite
  apply (finite.image projection).subset
  intro y hy
  obtain ⟨x, rfl⟩ := fills y
  exact ⟨x, saturated x hy, rfl⟩

end Q484.Curve
