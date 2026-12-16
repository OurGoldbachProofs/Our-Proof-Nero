import Mathlib

namespace Q484.Signed

variable (p : ℕ) [Fact p.Prime] {A B : Type*} [AddCommGroup A] [AddCommGroup B]
  [Module ℤ_[p] A] [Module ℤ_[p] B] [Module.Finite ℤ_[p] B]

theorem padicAutomatic_smul (f : A →+ B) (a : ℤ_[p]) (x : A) :
    f (a • x) = a • f x := by
  apply sub_eq_zero.mp
  let I := IsLocalRing.maximalIdeal ℤ_[p]
  have hi : I ≠ ⊤ := Ideal.IsMaximal.ne_top inferInstance
  rw [← Submodule.mem_bot (R := ℤ_[p]),
    ← Ideal.iInf_pow_smul_eq_bot_of_isLocalRing I hi, Submodule.mem_iInf]
  intro n
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp (PadicInt.appr_spec n a)
  have he : f (a • x) - a • f x =
      (p : ℤ_[p]) ^ n • (f (b • x) - b • f x) := by
    calc
      _ = f ((a - (a.appr n : ℤ_[p])) • x) - (a - (a.appr n : ℤ_[p])) • f x := by
        rw [sub_smul, sub_smul, map_sub, Nat.cast_smul_eq_nsmul,
          Nat.cast_smul_eq_nsmul, map_nsmul]
        abel
      _ = _ := by
        rw [hb, mul_smul, mul_smul, smul_sub, ← Nat.cast_pow,
          Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, map_nsmul]
  rw [he]
  apply Submodule.smul_mem_smul _ (Submodule.mem_top)
  exact Ideal.pow_mem_pow (by
    unfold I
    rw [PadicInt.maximalIdeal_eq_span_p]
    exact Ideal.subset_span (Set.mem_singleton _)) n

def padicAutomatic (f : A →+ B) : A →ₗ[ℤ_[p]] B where
  toFun := f
  map_add' := f.map_add
  map_smul' := padicAutomatic_smul p f

@[simp] theorem padicAutomatic_apply (f : A →+ B) (x : A) :
    padicAutomatic p f x = f x := rfl

end Q484.Signed
