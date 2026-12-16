import Mathlib

namespace Q484.Signed

variable {A : Type*} [AddCommGroup A]

theorem shaTorsionOfRankZero {R : Type*} [CommRing R] [IsDomain R] [Module R A]
    (hr : Module.rank R A = 0) : Module.IsTorsion R A := by
  intro x
  by_contra hn
  have hi : LinearIndependent R (fun _ : Unit => x) := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc i
    by_contra hne
    cases i
    exact hn ⟨⟨c (), mem_nonZeroDivisors_of_ne_zero hne⟩, by simpa using hc⟩
  have hl := hi.cardinal_lift_le_rank
  simp [hr] at hl

variable {p : ℕ} [Fact p.Prime] [Module ℤ_[p] A] [Module.Finite ℤ_[p] A]

/-- Apply to the finitely generated Pontryagin dual. -/
theorem shaFiniteOfTorsion (ht : Module.IsTorsion ℤ_[p] A) : Finite A := by
  obtain ⟨a, ha, hne⟩ := Submodule.annihilator_top_inter_nonZeroDivisors ht
  have hn : a ≠ 0 := nonZeroDivisors.ne_zero hne
  let I := Ideal.span {(p : ℤ_[p]) ^ a.valuation}
  have hI : I ≤ (⊤ : Submodule ℤ_[p] A).annihilator := by
    apply Ideal.span_le.mpr
    rintro _ (rfl : _ = (p : ℤ_[p]) ^ a.valuation)
    have hm := (⊤ : Submodule ℤ_[p] A).annihilator.mul_mem_left
      (↑((PadicInt.unitCoeff hn)⁻¹) : ℤ_[p]) ha
    have he : (↑((PadicInt.unitCoeff hn)⁻¹) : ℤ_[p]) * a =
        (p : ℤ_[p]) ^ a.valuation := by
      conv_lhs => rhs; rw [PadicInt.unitCoeff_spec hn]
      rw [← mul_assoc, Units.inv_mul, one_mul]
    rw [he] at hm
    exact hm
  have hz : I • (⊤ : Submodule ℤ_[p] A) = ⊥ := by
    apply eq_bot_iff.mpr
    apply Submodule.smul_le.mpr
    intro r hr x hx
    exact Submodule.mem_annihilator.mp (hI hr) x hx
  let _ : Finite (ℤ_[p] ⧸ I) := by
    change Finite (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ a.valuation})
    rw [← PadicInt.ker_toZModPow]
    exact Finite.of_injective _ (RingHom.quotientKerEquivRange
      (PadicInt.toZModPow a.valuation : ℤ_[p] →+* ZMod (p ^ a.valuation))).injective
  have hq : Finite (A ⧸ I • (⊤ : Submodule ℤ_[p] A)) :=
    Module.finite_of_finite (ℤ_[p] ⧸ I)
  rw [hz] at hq
  exact Finite.of_injective _ (Submodule.quotEquivOfEqBot
    (⊥ : Submodule ℤ_[p] A) rfl).symm.injective

theorem shaFinite (hr : Module.rank ℤ_[p] A = 0) : Finite A :=
  shaFiniteOfTorsion (shaTorsionOfRankZero hr)

open scoped TensorProduct

theorem shaFiniteOfRationalization
    (h : Module.finrank ℚ_[p] (ℚ_[p] ⊗[ℤ_[p]] A) = 0) : Finite A := by
  have hbc : IsBaseChange ℚ_[p] (TensorProduct.mk ℤ_[p] ℚ_[p] A 1) :=
    TensorProduct.isBaseChange _ _ _
  have hz : Module.finrank ℤ_[p] A = 0 := hbc.finrank_eq.symm.trans h
  apply shaFinite (p := p)
  rw [← Module.finrank_eq_rank, hz, Nat.cast_zero]

end Q484.Signed
