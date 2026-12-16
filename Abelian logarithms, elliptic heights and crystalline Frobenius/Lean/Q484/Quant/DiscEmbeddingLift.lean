import Q484.Local.WholeBudget
import Q484.Smooth.PathBound
import Q484.Criterion.CorrectedFrob

namespace Q484.Quant
open Q484.Local Q484.Smooth Q484.Criterion

variable {F K I J : Type} [Field F] [Field K] [Fintype I] [DecidableEq I]

/-- Use the same two rank corrections as in the local construction.
The estimate is uniform over the complex embeddings of the lift. -/
theorem disc_embedding_lift (σ : F →+* K) (π : Equiv.Perm I)
    (A V U lift : Matrix I I F) (original sample : Matrix I I K)
    (unused n c : ℕ) (hu : (A.map σ - original).rank ≤ unused)
    (hV : (1 - V).rank * n ≤ 2 * c * Fintype.card I)
    (hU : (1 - U).rank * n ≤ 2 * c * Fintype.card I)
    (hn : 0 < n) (hc : 4 * c ≤ n) (hs : unused ≤ Fintype.card I)
    (B : ℝ) (hB : 0 ≤ B) :
    let E := (A * V).map σ - original + sample * (1 - (waveShear π U).map σ)
    (lift.map σ).rank ≤ E.rank →
    (∀ i j (τ : F →+* ℂ), ‖τ (lift i j)‖ ≤ (E.rank : ℝ) * B) →
    (lift.map σ).rank * n ≤ unused * n + 4 * c * Fintype.card I ∧
    ∀ i j (τ : F →+* ℂ), ‖τ (lift i j)‖ ≤ 2 * Fintype.card I * B := by
  intro E hr ha
  obtain ⟨h1,h2⟩ := wholeBudget σ π A V U lift original sample unused n c hu hV hU B hB hr ha
  refine ⟨h1, fun i j τ => ?_⟩
  apply le_of_mul_le_mul_right _ (Nat.cast_pos (α := ℝ) |>.mpr hn)
  refine (h2 i j τ).trans ?_
  rw [mul_right_comm (2 * (Fintype.card I : ℝ)) B]
  apply mul_le_mul_of_nonneg_right _ hB
  have h : unused * n + 4 * c * Fintype.card I ≤ 2 * Fintype.card I * n := by
    refine (Nat.add_le_add (Nat.mul_le_mul_right n hs) (Nat.mul_le_mul_right _ hc)).trans ?_
    exact le_of_eq (by ring)
  exact_mod_cast h

variable [Fintype J]

theorem disc_embedding_path (terminal : Matrix I J ℂ) (layers : List (Matrix I I ℂ))
    (X : EuclideanSpace ℂ (I × J)) (hx : ∀ i j, X (i,j) = (layers.prod * terminal) i j)
    {B W : ℝ} (hb : 0 ≤ B) (hd : ∀ i j, ‖terminal i j‖ ≤ B)
    (hl : ∀ A ∈ layers, ∀ i j, ‖A i j‖ ≤ B)
    (hsize : Real.sqrt (Fintype.card (I × J)) *
      ((Fintype.card I : ℝ)^layers.length * B^(layers.length+1)) + 1 ≤ 2^W) :
    ‖X‖ + 1 ≤ 2^W := by
  refine le_trans (add_le_add_left ?_ 1) hsize
  rw [← sub_zero X]
  refine corrected_frob_bound _ _ (by positivity) ?_
  rintro ⟨i,j⟩
  simp only [PiLp.zero_apply, sub_zero, hx]
  exact pathEntry_bound terminal j layers i B (fun a => hd a j) hl

theorem disc_embedding_path_bits (terminal : Matrix I J ℂ) (layers : List (Matrix I I ℂ))
    (X : EuclideanSpace ℂ (I × J)) (hx : ∀ i j, X (i,j) = (layers.prod * terminal) i j)
    {b u W : ℝ} (hb : 0 ≤ b) (hu : 0 ≤ u)
    (hi : (Fintype.card I : ℝ) ≤ 2^b) (hj : (Fintype.card J : ℝ) ≤ 2^b)
    (hd : ∀ i j, ‖terminal i j‖ ≤ 2^u)
    (hl : ∀ A ∈ layers, ∀ i j, ‖A i j‖ ≤ 2^u)
    (hsize : (b + u) * (layers.length + 1 : ℝ) + 1 ≤ W) :
    ‖X‖ + 1 ≤ 2^W := by
  refine disc_embedding_path terminal layers X hx (by positivity) hd hl ?_
  have hs : Real.sqrt (Fintype.card (I × J)) ≤ 2^b := by
    apply (Real.sqrt_le_iff).mpr
    rw [Fintype.card_prod, Nat.cast_mul, sq]
    exact ⟨by positivity, mul_le_mul hi hj (by positivity) (by positivity)⟩
  have hp : 1 ≤ (2 : ℝ)^((b + u) * (layers.length + 1 : ℝ)) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  calc
    _ ≤ (2 : ℝ)^b * (((2 : ℝ)^b)^layers.length * ((2 : ℝ)^u)^(layers.length+1)) + 1 :=
      add_le_add_left (mul_le_mul hs
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hi _) (by positivity))
        (by positivity) (by positivity)) _
    _ = (2 : ℝ)^((b + u) * (layers.length + 1 : ℝ)) + 1 := by
      rw [← mul_assoc, ← pow_succ', ← mul_pow,
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_cast
    _ ≤ (2 : ℝ)^((b + u) * (layers.length + 1 : ℝ) + 1) := by
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
      linarith
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hsize

end Q484.Quant
