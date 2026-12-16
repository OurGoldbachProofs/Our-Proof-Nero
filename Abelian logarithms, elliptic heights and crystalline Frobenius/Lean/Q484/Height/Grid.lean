import Mathlib

namespace Q484.Height

/- Section 6, uniform bounds on blocks. The group here is one elliptic
projection. Exact order is used in its least-positive-multiple form. -/
theorem grid_injective {G : Type*} [AddCommGroup G] {N : ℕ} (x t : G)
    (h : ∀ d : ℕ, 0 < d → d < N → d • t ≠ 0) :
    Function.Injective (fun i : Fin N => x + i.val • t) := by
  have sep : ∀ i j : Fin N, i.val < j.val → i.val • t ≠ j.val • t := by
    intro i j hij he
    apply h (j.val - i.val) (by omega) (by omega)
    suffices (j.val - i.val) • t + i.val • t = 0 + i.val • t from
      add_right_cancel this
    rw [zero_add, ← add_smul, Nat.sub_add_cancel hij.le, he]
  intro i j he
  have eq : i.val • t = j.val • t := add_left_cancel he
  rcases lt_trichotomy i.val j.val with hl | hm | hr
  · exact (sep i j hl eq).elim
  · exact Fin.ext hm
  · exact (sep j i hr eq.symm).elim

/-- A translated torsion-free ball contains at most one division row.
The common multiple is supplied by the division equation. -/
theorem grid_ball_unique {G ι : Type*} [AddCommGroup G] (N : ℕ)
    (y : ι → G) (hy : Function.Injective y) (r : G)
    (hr : ∀ i, N • y i = r) (U : AddSubgroup G)
    (hu : ∀ z ∈ U, N • z = 0 → z = 0) (d : G) {i j : ι}
    (hi : y i - d ∈ U) (hj : y j - d ∈ U) : i = j := by
  apply hy
  apply sub_eq_zero.mp
  apply hu
  · simpa only [sub_sub_sub_cancel_right] using U.sub_mem hi hj
  · rw [smul_sub, hr, hr, sub_self]

theorem grid_exception_count {ι D : Type*} [DecidableEq ι]
    (deleted : Finset D) (bad : D → Finset ι)
    (unique : ∀ d ∈ deleted, ∀ i ∈ bad d, ∀ j ∈ bad d, i = j) :
    (deleted.biUnion bad).card ≤ deleted.card := by
  calc
    _ ≤ ∑ d ∈ deleted, (bad d).card := Finset.card_biUnion_le
    _ ≤ ∑ _d ∈ deleted, (1 : ℕ) :=
      Finset.sum_le_sum fun d hd => Finset.card_le_one.mpr (unique d hd)
    _ = _ := by simp

/-- In the formal parameter, vanishing forces the linear term to
have size bounded by the quadratic remainder. -/
theorem grid_parameter_zero {size radius : ℝ} (hn : 0 ≤ size)
    (hs : size < radius) (he : radius * size ≤ size ^ 2) : size = 0 := by
  by_contra h
  have hp := mul_lt_mul_of_pos_right hs (lt_of_le_of_ne hn (Ne.symm h))
  exact (not_lt_of_ge he) (by simpa only [pow_two] using hp)

theorem grid_receiving_avoid {G : Type*} [AddCommGroup G] (U : AddSubgroup G)
    (N : ℕ) (hu : ∀ z ∈ U, N • z = 0 → z = 0)
    {t x d : G} (ht : N • t = 0) (hne : t ≠ 0) (hx : x ∈ U) (hd : d ∈ U) :
    t + x - d ∉ U := by
  intro hm
  apply hne
  apply hu t _ ht
  simpa only [sub_add_cancel, add_sub_cancel_right] using U.sub_mem (U.add_mem hm hd) hx

/- Section 6, original shifts. Composition in the endomorphism ring. -/
theorem grid_right_correction {R : Type*} [Ring R] (P A B C : R) :
    P * (A * C - B) = P * A * (C - 1) + P * (A - B) := by
  simp only [mul_sub, mul_one, mul_assoc]
  abel

/- Lines 1835–1845. Apply to the logarithm of the modulus in a
selected torus chart, with bounded defect from the addition graph. -/
theorem grid_add_error {G : Type*} [AddCommGroup G] (f : G → ℝ)
    {C : ℝ} (hc : 0 ≤ C) (hf : ∀ x y, |f (x + y) - f x - f y| ≤ C)
    (x : G) (n : ℕ) :
    |f ((n + 1) • x) - ((n : ℝ) + 1) * f x| ≤ n * C := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, succ_nsmul x]
    have h := abs_le.mp (hf ((n + 1) • x) x)
    have k := abs_le.mp ih
    apply abs_le.mpr
    constructor <;> linarith

theorem grid_torus_bound {G : Type*} [AddCommGroup G] (f : G → ℝ)
    {C : ℝ} (hc : 0 ≤ C) (hf : ∀ x y, |f (x + y) - f x - f y| ≤ C)
    (x r : G) {a n : ℕ} (ha : a ≤ n)
    (he : (n + 1) • x = (a + 1) • r) : |f x| ≤ |f r| + 2 * C := by
  have hx := grid_add_error f hc hf x n
  rw [he] at hx
  have hr := grid_add_error f hc hf r a
  have hn : (a : ℝ) ≤ n := by exact_mod_cast ha
  have h1 := mul_le_mul_of_nonneg_right hn hc
  have h2 := mul_le_mul_of_nonneg_right hn (abs_nonneg (f r))
  have h3 := mul_le_mul_of_nonneg_left (le_abs_self (f r))
    (show 0 ≤ (a : ℝ) + 1 by positivity)
  have h4 := mul_le_mul_of_nonneg_left (neg_le_abs (f r))
    (show 0 ≤ (a : ℝ) + 1 by positivity)
  have hp : 0 < (n : ℝ) + 1 := by positivity
  obtain ⟨hl, hu⟩ := abs_le.mp hx
  obtain ⟨hl', hu'⟩ := abs_le.mp hr
  apply abs_le.mpr
  constructor <;> apply le_of_mul_le_mul_left _ hp <;> linarith

end Q484.Height
