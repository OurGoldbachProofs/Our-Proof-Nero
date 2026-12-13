import Mathlib

namespace E949.Iso
variable {X : Type*} [AddCommGroup X] [Module ℚ X]

theorem multiple_inj (n : ℕ) : Function.Injective (fun y : X => (n+1) • y) := by
  intro x y h
  have hn : ((n+1 : ℕ) : ℚ) ≠ 0 := by positivity
  have he : ((n+1 : ℕ) : ℚ) • x = ((n+1 : ℕ) : ℚ) • y := by simpa only [Nat.cast_smul_eq_nsmul] using h
  have hc := congrArg (fun v : X => (((n+1 : ℕ) : ℚ)⁻¹) • v) he
  simpa only [smul_smul,inv_mul_cancel₀ hn,one_smul] using hc

theorem rational_line_iff (x y : X) :
    (∃ r : ℚ, y = r • x) ↔
      ∃ n m : ℕ, (n+1) • y = m • x ∨ (n+1) • y = m • (-x) := by
  constructor
  · rintro ⟨q,rfl⟩
    obtain ⟨n,hn⟩ : ∃ n : ℕ, q.den = n+1 := ⟨q.den - 1,by have := q.den_pos; omega⟩
    have d : (n+1) • (q • x) = q.num • x := by
      calc
        _ = ((q.den : ℚ) * q) • x := by rw [hn,mul_smul,Nat.cast_smul_eq_nsmul]
        _ = (q.num : ℚ) • x := by
          have hden : (q.den : ℚ) ≠ 0 := by positivity
          have eq := (div_eq_iff hden).mp (Rat.num_div_den q)
          rw [mul_comm,← eq]
        _ = _ := by rw [Int.cast_smul_eq_zsmul]
    refine ⟨n, q.num.natAbs, ?_⟩
    rw [d]
    cases q.num with
    | ofNat m => left; simp
    | negSucc m =>
      right
      change -((m+1 : ℕ) : ℤ) • x = (m+1 : ℕ) • (-x)
      rw [neg_smul,smul_neg, Nat.cast_smul_eq_nsmul]
  · rintro ⟨n,m,h⟩
    have hn : ((n+1 : ℕ) : ℚ) ≠ 0 := by positivity
    have f : ∀ z : X, (n+1) • y = m • z →
        y = ((((n+1 : ℕ) : ℚ)⁻¹) * (m : ℚ)) • z := by
      intro z hz
      have he : ((n+1 : ℕ) : ℚ) • y = (m : ℚ) • z := by simpa only [Nat.cast_smul_eq_nsmul] using hz
      rw [mul_smul,← he,smul_smul,inv_mul_cancel₀ hn,one_smul]
    rcases h with h | h
    · exact ⟨_,f x h⟩
    · exact ⟨-((((n+1 : ℕ) : ℚ)⁻¹) * (m : ℚ)),by rw [f (-x) h,smul_neg,neg_smul]⟩
#print axioms rational_line_iff
end E949.Iso
