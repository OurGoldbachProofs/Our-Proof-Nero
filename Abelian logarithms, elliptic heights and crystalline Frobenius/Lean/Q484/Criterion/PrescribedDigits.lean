import Q484.Criterion.NetworkDigits

namespace Q484.Criterion

open Polynomial Q484.Readout

private def constantWord (r : ℕ) (b : Bool) (j : Fin (2*r+1)) : ℤ :=
  if b then (if j.val = r then 1 else 0) else 0

private theorem constantWord_poly (r : ℕ) (b : Bool) :
    gaussianDigit r (constantWord r b) (fun _ => 0) =
      if b then (X : ℂ[X]) ^ r else 0 := by
  cases b
  · simp [gaussianDigit, digitPoly, shiftedPoly, constantWord]
  · let k : Fin (2*r+1) := ⟨r, by omega⟩
    have h : digitPoly r (constantWord r true) = (X : ℂ[X]) ^ r := by
      rw [digitPoly, shiftedPoly, Finset.sum_eq_single k]
      · simp [constantWord, k]
      · intro j _ hj
        have hne : j.val ≠ r := fun h => hj (Fin.ext h)
        simp [constantWord, hne]
      · simp
    rw [gaussianDigit, h]
    simp [digitPoly, shiftedPoly]

/-- Prescribed structural zeros and identities survive every nonzero
interpolation node. The remaining parameters use ordinary binary rounding. -/
theorem networkDigitsWithMask {σ : Type} (r : ℕ) (x : σ → ℂ) (mask : σ → Option Bool)
    (hx : ∀ i, ‖x i‖ ≤ 2^r)
    (hm : ∀ i b, mask i = some b → x i = if b then 1 else 0) :
    ∃ u v : σ → Fin (2*r+1) → ℤ,
      (∀ i j, (u i j).natAbs < 2 ∧ (v i j).natAbs < 2) ∧
      (∀ i, ‖x i - radixEval r (fun j => gaussianDigit r (u j) (v j)) 2
        (MvPolynomial.X i)‖ ≤ 2 / (2 : ℝ)^r) ∧
      (∀ i n, ‖(gaussianDigit r (u i) (v i)).coeff n‖ ≤ 2) ∧
      ∀ i b, mask i = some b → ∀ z : ℂ, z ≠ 0 →
        radixEval r (fun j => gaussianDigit r (u j) (v j)) z (MvPolynomial.X i) =
          if b then 1 else 0 := by
  obtain ⟨a, c, hd, he, hc⟩ := networkDigits r x hx
  let u := fun i => (mask i).elim (a i) (constantWord r)
  let v := fun i => (mask i).elim (c i) (fun _ _ => (0 : ℤ))
  have hp (i : σ) (b : Bool) (hi : mask i = some b) :
      gaussianDigit r (u i) (v i) = if b then (X : ℂ[X]) ^ r else 0 := by
    simpa [u, v, hi] using constantWord_poly r b
  have fixed (i : σ) (b : Bool) (hi : mask i = some b) (z : ℂ) (hz : z ≠ 0) :
      radixEval r (fun j => gaussianDigit r (u j) (v j)) z (MvPolynomial.X i) =
        if b then 1 else 0 := by
    rw [radixEval, MvPolynomial.eval₂Hom_X', hp i b hi]
    cases b <;> simp [hz]
  refine ⟨u, v, ?_, ?_, ?_, fixed⟩
  · intro i j
    cases hi : mask i with
    | none => simpa [u, v, hi] using hd i j
    | some b =>
      cases b <;> by_cases h : j.val = r <;> simp [u, v, hi, constantWord, h]
  · intro i
    cases hi : mask i with
    | none =>
      simpa [radixEval, MvPolynomial.eval₂Hom_X', u, v, hi] using he i
    | some b =>
      rw [fixed i b hi 2 (by norm_num), hm i b hi, sub_self, norm_zero]
      positivity
  · intro i n
    cases hi : mask i with
    | none => simpa [u, v, hi] using hc i n
    | some b =>
      rw [hp i b hi]
      cases b
      · simp
      · change ‖((X : ℂ[X]) ^ r).coeff n‖ ≤ 2
        rw [coeff_X_pow]
        split <;> norm_num

end Q484.Criterion
