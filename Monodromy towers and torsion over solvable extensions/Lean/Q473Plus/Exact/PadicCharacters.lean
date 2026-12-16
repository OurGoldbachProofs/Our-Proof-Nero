import Q473Plus.Exact.QuotientOrdered
namespace Q473Plus.Exact
open Module
variable {p : ℕ} [Fact p.Prime]
noncomputable section
def scalarIntegers (p : ℕ) [Fact p.Prime] : Submodule ℤ_[p] ℚ_[p] :=
  LinearMap.range (Algebra.linearMap ℤ_[p] ℚ_[p])
abbrev PadicCharacters (p : ℕ) [Fact p.Prime] := ℚ_[p] ⧸ scalarIntegers p

def characterMap (e : ℕ) : ℤ_[p] →+ PadicCharacters p where
  toFun z := (scalarIntegers p).mkQ (((p : ℚ_[p])^e)⁻¹ * (z : ℚ_[p]))
  map_zero' := by simp
  map_add' := by intros; simp [mul_add]

theorem character_zero (e : ℕ) (z : ℤ_[p]) :
    characterMap e z = 0 ↔ PadicInt.toZModPow e z = 0 := by
  have hp : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  change (scalarIntegers p).mkQ _ = 0 ↔ _
  rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero,← RingHom.mem_ker,
    PadicInt.ker_toZModPow,Ideal.mem_span_singleton]
  constructor
  · rintro ⟨y,hy⟩
    change (y : ℚ_[p]) = ((p : ℚ_[p])^e)⁻¹ * (z : ℚ_[p]) at hy
    refine ⟨y,Subtype.ext ?_⟩
    change (z : ℚ_[p]) = (((p : ℤ_[p])^e * y : ℤ_[p]) : ℚ_[p])
    simp [hy,mul_inv_cancel_left₀ (pow_ne_zero e hp)]
  · rintro ⟨y,rfl⟩
    refine ⟨y,?_⟩
    change (y : ℚ_[p]) = _
    simp [inv_mul_cancel_left₀ (pow_ne_zero e hp)]
end
end Q473Plus.Exact
