import Mathlib

namespace Q484.Stopping

variable {A B : Type*}

/-- A map with mutually equivalent fibres preserves the density bound on pullback. -/
theorem uniform_pullback_of_equiv (f : A → B)
    (e : ∀ b c : B, Nonempty ({a // f a = b} ≃ {a // f a = c}))
    (P : B → Prop) (q : ℕ) (h : Nat.card B ≤ q * Nat.card {b // P b}) :
    Nat.card A ≤ q * Nat.card {a // P (f a)} := by
  classical
  cases isEmpty_or_nonempty B with
  | inl hb =>
    have : IsEmpty A := ⟨fun a => hb.false (f a)⟩
    simp
  | inr hb =>
    obtain ⟨c⟩ := hb
    let E : ∀ b : B, {a // f a = b} ≃ {a // f a = c} :=
      fun b => Classical.choice (e b c)
    let F : A ≃ B × {a // f a = c} :=
      { toFun := fun a => (f a, E (f a) ⟨a, rfl⟩)
        invFun := fun x => ((E x.1).symm x.2).val
        left_inv := by intro a; simp
        right_inv := by
          rintro ⟨b, t⟩
          obtain ⟨⟨a, rfl⟩, rfl⟩ := (E b).surjective t
          change (fun z : {x // f x = f a} => (f z.val, E (f z.val) ⟨z.val, rfl⟩))
            ((E (f a)).symm (E (f a) ⟨a, rfl⟩)) = _
          rw [Equiv.symm_apply_apply] }
    let D : {a // P (f a)} ≃ {b // P b} × {a // f a = c} :=
      { toFun := fun a => (⟨f a.val, a.property⟩, (F a.val).2)
        invFun := fun x => ⟨F.symm (x.1.val, x.2), by
          change P (F (F.symm (x.1.val, x.2))).1
          rw [F.apply_symm_apply]
          exact x.1.property⟩
        left_inv := by
          intro a
          apply Subtype.ext
          exact F.symm_apply_apply a.val
        right_inv := by
          intro x
          apply Prod.ext
          · apply Subtype.ext
            exact congrArg Prod.fst (F.apply_symm_apply (x.1.val, x.2))
          · change (F (F.symm (x.1.val, x.2))).2 = x.2
            rw [Equiv.apply_symm_apply] }
    rw [Nat.card_congr F, Nat.card_congr D, Nat.card_prod, Nat.card_prod, ← mul_assoc]
    exact Nat.mul_le_mul_right _ h

theorem uniform_pullback (f : A → B) (_hf : Function.Surjective f)
    (e : ∀ b c : B, Nonempty ({a // f a = b} ≃ {a // f a = c}))
    (P : B → Prop) (q : ℕ) (h : Nat.card B ≤ q * Nat.card {b // P b}) :
    Nat.card A ≤ q * Nat.card {a // P (f a)} :=
  uniform_pullback_of_equiv f e P q h

end Q484.Stopping


