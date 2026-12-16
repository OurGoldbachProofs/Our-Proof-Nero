import Q484.Signed.Units
namespace Q484.Signed
variable {p : ℕ} [Fact p.Prime]
theorem signedFieldNonzero (K : Type*) [Field K] [CharZero K] (hp : 2 < p) (a : ℤ) (ha : (p : ℤ) ∣ a) :
    (p : K) - ((a : K) - 1)^2 ≠ 0 ∧
    (2 : K) - a ≠ 0 ∧ (p : K) + 1 - a ≠ 0 := by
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

