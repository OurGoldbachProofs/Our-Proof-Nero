import Mathlib


namespace Q484.Signed
open Module
open scoped TensorProduct

/-- For a separating family of characters with finite dual group, every
value lies in the torsion of order dividing the cardinality of that group. -/
theorem finite_of_finite_dual {A D C : Type*} [AddCommGroup A] [AddCommGroup D]
    [AddCommGroup C] [Finite C] (pair : C →+ A →+ D)
    (sep : ∀ a b : A, (∀ χ, pair χ a = pair χ b) → a = b)
    (torsion : ∀ n : ℕ, n ≠ 0 → Finite {d : D // n • d = 0}) : Finite A := by
  letI := Fintype.ofFinite C
  letI := torsion (Fintype.card C) Fintype.card_ne_zero
  have h (a : A) (χ : C) : Fintype.card C • pair χ a = 0 := by
    have hz : Fintype.card C • χ = 0 := by simpa using card_nsmul_eq_zero χ
    have he := congrArg pair hz
    rw [map_nsmul, map_zero] at he
    exact DFunLike.congr_fun he a
  let f : A → C → {d : D // Fintype.card C • d = 0} := fun a χ => ⟨pair χ a, h a χ⟩
  exact Finite.of_injective f (fun a b e => sep a b fun χ =>
    congrArg Subtype.val (congrFun e χ))

end Q484.Signed
