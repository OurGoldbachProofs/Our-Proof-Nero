import Q484.Compression.CharacterCount

namespace Q484.Compression

variable {ι : Type*} [Fintype ι] {N : ℕ} [NeZero N]

/-- Fourier character of the frequency vector a, also for composite N. -/
noncomputable def gridCharacter (a : ι → ZMod N) : AddChar (ι → ZMod N) ℂ where
  toFun t := ∏ i, ZMod.stdAddChar (a i * t i)
  map_zero_eq_one' := by simp
  map_add_eq_mul' s t := by
    simp only [Pi.add_apply, mul_add, AddChar.map_add_eq_mul, Finset.prod_mul_distrib]

theorem gridCharacter_test [DecidableEq ι] (a : ι → ZMod N) (i : ι) :
    gridCharacter a (fun j => if j = i then 1 else 0) = ZMod.stdAddChar (a i) := by
  change (∏ j, ZMod.stdAddChar (a j * (if j = i then 1 else 0))) = _
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

theorem gridCharacter_injective :
    Function.Injective (gridCharacter (ι := ι) (N := N)) := by
  classical
  intro a b h
  funext i
  apply ZMod.injective_stdAddChar
  rw [← gridCharacter_test a i, ← gridCharacter_test b i, h]

noncomputable def dualGrid (ι : Type*) [Fintype ι] (N : ℕ) [NeZero N] :
    (ι → ZMod N) ≃ AddChar (ι → ZMod N) ℂ := by
  classical
  refine Equiv.ofBijective gridCharacter ?_
  apply (Fintype.bijective_iff_injective_and_card gridCharacter).mpr
  exact ⟨gridCharacter_injective, AddChar.card_eq.symm⟩

theorem dualGrid_apply (a t : ι → ZMod N) :
    dualGrid ι N a t = ∏ i, ZMod.stdAddChar (a i * t i) := rfl

theorem dualGrid_add (a b : ι → ZMod N) :
    dualGrid ι N (a + b) = dualGrid ι N a * dualGrid ι N b := by
  ext t
  change dualGrid ι N (a + b) t = dualGrid ι N a t * dualGrid ι N b t
  simp only [dualGrid_apply, Pi.add_apply, add_mul, AddChar.map_add_eq_mul,
    Finset.prod_mul_distrib]

noncomputable def finGridEquiv (ι : Type*) (N : ℕ) [NeZero N] :
    (ι → Fin N) ≃ (ι → ZMod N) where
  toFun a i := (a i).val
  invFun t i := ⟨(t i).val, ZMod.val_lt (t i)⟩
  left_inv a := by
    funext i
    apply Fin.ext
    exact (ZMod.val_natCast _ _).trans (Nat.mod_eq_of_lt (a i).isLt)
  right_inv t := by
    funext i
    exact ZMod.natCast_zmod_val (t i)

noncomputable def finDualGrid (ι : Type*) [Fintype ι] (N : ℕ) [NeZero N] :
    (ι → Fin N) ≃ AddChar (ι → ZMod N) ℂ :=
  (finGridEquiv ι N).trans (dualGrid ι N)

theorem finDualGrid_apply (a : ι → Fin N) (t : ι → ZMod N) :
    finDualGrid ι N a t = ∏ i, ZMod.stdAddChar (((a i).val : ZMod N) * t i) := rfl

end Q484.Compression
