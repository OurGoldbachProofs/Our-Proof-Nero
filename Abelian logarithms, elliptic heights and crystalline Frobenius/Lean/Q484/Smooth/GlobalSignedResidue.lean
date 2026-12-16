import Q484.Smooth.GlobalRelabel

namespace Q484.Smooth
open Q484.Compression

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {d N : ℕ} [NeZero N] {K : Type*} [Field K]

theorem globalSignedResidue (κ : (ZMod N)ˣ) (g : Matrix (Fin d) (Fin d) (ZMod N))
    (l : ↥(allSelections α (β × Fin d)) → ZMod N)
    (y y' : α × β → Fin d → ZMod N)
    (h : ∀ r j, ∑ i, y' r i * g i j = (κ : ZMod N) * y r j)
    (τ : K →+* ℂ) (ζ : K) (hζ : τ ζ = ZMod.stdAddChar κ.val) (s : ℤ) :
    τ ((ζ ^ s) ^ (globalResidue l y).val) =
      (ZMod.stdAddChar (globalResidue (globalRelabel κ g l) y')) ^ s := by
  have hp (n : ℕ) : ZMod.stdAddChar ((κ : ZMod N) * (n : ZMod N)) =
      (ZMod.stdAddChar κ.val) ^ n := by
    induction n with
    | zero => simp [AddChar.map_zero_eq_one]
    | succ n ih =>
      rw [Nat.cast_succ, mul_add, mul_one, AddChar.map_add_eq_mul, ih, pow_succ]
  have he := hp (globalResidue l y).val
  rw [ZMod.natCast_zmod_val] at he
  rw [globalResidue_relabel κ g l y y' h, he, map_pow, map_zpow₀, hζ]
  rw [← zpow_natCast, ← zpow_mul, mul_comm s, zpow_mul, zpow_natCast]

private theorem stdAddChar_val_pow (a b : ZMod N) :
    (ZMod.stdAddChar a) ^ b.val = ZMod.stdAddChar (a * b) := by
  have hp (n : ℕ) : (ZMod.stdAddChar a) ^ n = ZMod.stdAddChar (a * (n : ZMod N)) := by
    induction n with
    | zero => simp [AddChar.map_zero_eq_one]
    | succ n ih =>
      rw [Nat.cast_succ, mul_add, mul_one, AddChar.map_add_eq_mul, ih.symm, pow_succ]
  simpa only [ZMod.natCast_zmod_val] using hp b.val

theorem globalSignedRoot (τ : K →+* ℂ) (ζ' : K)
    (hζ' : τ ζ' = ZMod.stdAddChar (1 : ZMod N)) (s : ℤ) (a : ZMod N) :
    τ ((ζ' ^ s) ^ a.val) = (ZMod.stdAddChar a) ^ s := by
  rw [map_pow, map_zpow₀, hζ', ← zpow_natCast, ← zpow_mul, mul_comm s,
    zpow_mul, zpow_natCast, stdAddChar_val_pow, one_mul]

theorem globalSignedRoot_exists (κ : (ZMod N)ˣ) (τ : K →+* ℂ) (ζ : K)
    (hζ : τ ζ = ZMod.stdAddChar κ.val) :
    ∃ ζ' : K, τ ζ' = ZMod.stdAddChar (1 : ZMod N) ∧ ζ' ^ κ.val.val = ζ ∧
      ∀ (s : ℤ) (a : ZMod N), τ ((ζ' ^ s) ^ a.val) = (ZMod.stdAddChar a) ^ s := by
  let ζ' := ζ ^ (κ⁻¹ : (ZMod N)ˣ).val.val
  have hζ' : τ ζ' = ZMod.stdAddChar (1 : ZMod N) := by
    unfold ζ'
    rw [map_pow, hζ, stdAddChar_val_pow, Units.mul_inv]
  refine ⟨ζ', hζ', ?_, globalSignedRoot τ ζ' hζ'⟩
  apply τ.injective
  rw [map_pow, hζ', stdAddChar_val_pow, one_mul, hζ]

end Q484.Smooth
