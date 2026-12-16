import Mathlib

namespace Q484.Signed

variable {p : ℕ} [Fact p.Prime]

/-- First column and determinant numerator factor in the signed change of basis. -/
theorem signedResidues (hp : 2 < p) (a : ℤ) (ha : (p : ℤ) ∣ a) :
    (p : ZMod p) - ((a : ZMod p) - 1)^2 ≠ 0 ∧
    (2 : ZMod p) - a ≠ 0 ∧ (p : ZMod p) + 1 - a ≠ 0 := by
  have h₂ : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by simpa using h
    exact (Nat.not_dvd_of_pos_of_lt (by decide) hp)
      ((CharP.cast_eq_zero_iff (ZMod p) p 2).mp h')
  have ha₀ : (a : ZMod p) = 0 := by
    obtain ⟨k, rfl⟩ := ha
    simp
  simp [ha₀, h₂]

private theorem unitOfSignedResidue (x : ℤ_[p]) (hx : PadicInt.toZMod x ≠ 0) :
    IsUnit x := by
  by_contra h
  have hm : x ∈ IsLocalRing.maximalIdeal ℤ_[p] := h
  rw [← PadicInt.ker_toZMod] at hm
  exact hx hm

theorem signedUnits (hp : 2 < p) (a : ℤ) (ha : (p : ℤ) ∣ a) :
    IsUnit ((p : ℤ_[p]) - ((a : ℤ_[p]) - 1)^2) ∧
    IsUnit ((2 : ℤ_[p]) - a) ∧ IsUnit ((p : ℤ_[p]) + 1 - a) := by
  obtain ⟨h₁, h₂, h₃⟩ := signedResidues hp a ha
  refine ⟨unitOfSignedResidue _ ?_, unitOfSignedResidue _ ?_, unitOfSignedResidue _ ?_⟩
  · simpa using h₁
  · rw [map_sub, ← one_add_one_eq_two, map_add, map_one, one_add_one_eq_two, map_intCast]
    exact h₂
  · simpa using h₃

theorem signedRationalNonzero (hp : 2 < p) (a : ℤ) (ha : (p : ℤ) ∣ a) :
    (p : ℚ) - ((a : ℚ) - 1)^2 ≠ 0 ∧
    (2 : ℚ) - a ≠ 0 ∧ (p : ℚ) + 1 - a ≠ 0 := by
  obtain ⟨h₁, h₂, h₃⟩ := signedResidues hp a ha
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have e : (p : ℤ) - (a - 1)^2 = 0 := by exact_mod_cast h
    apply h₁
    simpa using congrArg (fun x : ℤ => (x : ZMod p)) e
  · intro h
    have e : (2 : ℤ) - a = 0 := by exact_mod_cast h
    apply h₂
    simpa using congrArg (fun x : ℤ => (x : ZMod p)) e
  · intro h
    have e : (p : ℤ) + 1 - a = 0 := by exact_mod_cast h
    apply h₃
    simpa using congrArg (fun x : ℤ => (x : ZMod p)) e

end Q484.Signed
