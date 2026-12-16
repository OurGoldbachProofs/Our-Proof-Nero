import Q473Plus.Exact.PadicCharacters
namespace Q473Plus.Exact
open Module
variable {p : ℕ} [Fact p.Prime]
noncomputable section
theorem character_kernel (e : ℕ) :
    (characterMap (p := p) e).range =
      scalarKernel (PadicCharacters p) ((p : ℤ_[p])^e) := by
  have hp : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  let q := (scalarIntegers p).mkQ
  have sm (x : ℚ_[p]) : (p : ℤ_[p])^e • q x = q ((p : ℚ_[p])^e * x) := by
    rw [← map_smul,Algebra.smul_def,map_pow,map_natCast]
  ext x
  constructor
  · rintro ⟨z,rfl⟩
    change (p : ℤ_[p])^e • q (((p : ℚ_[p])^e)⁻¹ * (z : ℚ_[p])) = 0
    rw [sm,mul_inv_cancel_left₀ (pow_ne_zero e hp)]
    exact Submodule.Quotient.mk_eq_zero _ |>.mpr ⟨z,rfl⟩
  · obtain ⟨y,rfl⟩ := (scalarIntegers p).mkQ_surjective x
    intro hy
    change (p : ℤ_[p])^e • q y = 0 at hy
    rw [sm] at hy
    obtain ⟨z,hz⟩ := (Submodule.Quotient.mk_eq_zero _).mp hy
    change (z : ℚ_[p]) = (p : ℚ_[p])^e * y at hz
    refine ⟨z,?_⟩
    change q (((p : ℚ_[p])^e)⁻¹ * (z : ℚ_[p])) = q y
    rw [hz,inv_mul_cancel_left₀ (pow_ne_zero e hp)]

def character_cyclic (e : ℕ) :
    scalarKernel (PadicCharacters p) ((p : ℤ_[p])^e) ≃+ ZMod (p^e) := by
  let f := characterMap (p := p) e
  let g := (PadicInt.toZModPow (p := p) e).toAddMonoidHom
  have eq : f.ker = g.ker := by ext z;exact character_zero e z
  rw [← character_kernel]
  refine (QuotientAddGroup.quotientKerEquivRange f).symm.trans ?_
  refine (QuotientAddGroup.quotientAddEquivOfEq eq).trans ?_
  exact QuotientAddGroup.quotientKerEquivOfSurjective g
    (ZMod.ringHom_surjective (PadicInt.toZModPow e))
end
end Q473Plus.Exact
