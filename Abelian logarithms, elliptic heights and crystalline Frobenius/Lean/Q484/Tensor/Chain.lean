import Mathlib

namespace Q484.Tensor

/- Q484_Heights_Frobenius.tex, lines 470–476 and 510–528.
   The two entries of each pair record the unshifted and shifted values
   of a coordinate factor. A missing register gives equal entries.
   These calculations take place after expansion in tensor coordinates. -/

theorem chainStateDimension (H m labels N b selections : ℕ)
    (h : m * labels = N ^ b) :
    H * (m * labels) ^ selections = H * N ^ (b * selections) := by
  rw [h, pow_mul]

variable {R : Type*} [CommRing R]

/-- Alternating sum over all choices of shifts, in register order. -/
def chainDifference : ℕ → (List Bool → R) → R
  | 0, f => f []
  | n + 1, f => chainDifference n (fun t => f (true :: t)) -
      chainDifference n (fun t => f (false :: t))

def chainMonomial : List (R × R) → List Bool → R
  | [], _ => 1
  | _ :: _, [] => 0
  | x :: xs, b :: bs => (if b then x.2 else x.1) * chainMonomial xs bs

theorem chainDifference_monomial (xs : List (R × R)) (a : R) :
    chainDifference xs.length (fun t => a * chainMonomial xs t) =
      a * (xs.map (fun x => x.2 - x.1)).prod := by
  induction xs generalizing a with
  | nil => simp [chainDifference, chainMonomial]
  | cons x xs ih =>
    simp only [List.length_cons, chainDifference, chainMonomial, Bool.false_eq_true,
      ↓reduceIte, List.map_cons, List.prod_cons, ← mul_assoc]
    rw [ih, ih]
    ring

theorem chainDifference_missing (xs : List (R × R)) (a x : R)
    (h : (x, x) ∈ xs) :
    chainDifference xs.length (fun t => a * chainMonomial xs t) = 0 := by
  rw [chainDifference_monomial]
  have hz : (0 : R) ∈ xs.map (fun y => y.2 - y.1) :=
    List.mem_map.mpr ⟨(x, x), h, sub_self x⟩
  have hzero : ∀ ys : List R, 0 ∈ ys → ys.prod = 0 := by
    intro ys
    induction ys with
    | nil => simp
    | cons y ys ih =>
      intro hy
      rcases List.mem_cons.mp hy with h | h
      · subst y
        simp
      · rw [List.prod_cons, ih h, mul_zero]
  rw [hzero _ hz, mul_zero]

theorem chainDifference_full (xs : List (R × R)) (a : R) :
    chainDifference xs.length (fun t =>
      a * chainMonomial (xs.map (fun x => (x.1, x.1 + x.2))) t) =
      a * (xs.map Prod.snd).prod := by
  simpa [List.map_map, Function.comp_def] using
    chainDifference_monomial (xs.map (fun x => (x.1, x.1 + x.2))) a

theorem chainDifference_sum {ι : Type*} (s : Finset ι) (n : ℕ)
    (f : ι → List Bool → R) :
    chainDifference n (fun t => ∑ i ∈ s, f i t) =
      ∑ i ∈ s, chainDifference n (f i) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [chainDifference]
    rw [ih (fun i t => f i (true :: t)), ih (fun i t => f i (false :: t)),
      Finset.sum_sub_distrib]

/-- A retained column has correct-word probability equal to the product
    of the correct test entries. The complementary mass bounds its error. -/
theorem chainWrongMass {ι : Type*} (s : Finset ι) (p : ι → ℝ) (ε : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hu : ∀ i, p i ≤ 1) (he : ∀ i, 1 - p i ≤ ε) :
    1 - ∏ i ∈ s, p i ≤ (s.card : ℝ) * ε := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
    have hscaled := mul_le_mul_of_nonneg_left ih (hp i)
    have hε : 0 ≤ ε := (sub_nonneg.mpr (hu i)).trans (he i)
    have hbound := mul_le_mul_of_nonneg_right (hu i)
      (mul_nonneg (Nat.cast_nonneg (α := ℝ) s.card) hε)
    linarith only [he i, hscaled, hbound]

end Q484.Tensor
