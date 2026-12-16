import Mathlib

namespace Q484.Signed

variable {A : Type*} [AddCommGroup A]

def cyclotomicStableEquiv (σ : A ≃+ A) (B : AddSubgroup A)
    (h : ∀ b, b ∈ B ↔ σ b ∈ B) : B ≃+ B where
  toFun b := ⟨σ b.val, (h b.val).mp b.property⟩
  invFun b := ⟨σ.symm b.val, (h _).mpr (by rw [σ.apply_symm_apply]; exact b.property)⟩
  left_inv b := Subtype.ext (σ.symm_apply_apply b.val)
  right_inv b := Subtype.ext (σ.apply_symm_apply b.val)
  map_add' b c := Subtype.ext (map_add σ b.val c.val)

theorem cyclotomicStableEquiv_val (σ : A ≃+ A) (B : AddSubgroup A)
    (h : ∀ b, b ∈ B ↔ σ b ∈ B) (b : B) :
    (cyclotomicStableEquiv σ B h b).val = σ b.val := rfl

theorem cyclotomicStable_of_mk {D : AddSubgroup A}
    (σ : (A ⧸ D) ≃+ (A ⧸ D)) (B : AddSubgroup (A ⧸ D))
    (h : ∀ b : A, QuotientAddGroup.mk b ∈ B ↔ σ (QuotientAddGroup.mk b) ∈ B) :
    ∀ b, b ∈ B ↔ σ b ∈ B := by
  intro b
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective b
  exact h a

theorem cyclotomicStable_of_representatives {D : AddSubgroup A}
    (σ : (A ⧸ D) ≃+ (A ⧸ D)) (B : AddSubgroup (A ⧸ D)) (f : A → A)
    (act : ∀ b : A, σ (QuotientAddGroup.mk b) = QuotientAddGroup.mk (f b))
    (h : ∀ b : A, QuotientAddGroup.mk b ∈ B ↔ QuotientAddGroup.mk (f b) ∈ B) :
    ∀ b, b ∈ B ↔ σ b ∈ B := by
  apply cyclotomicStable_of_mk σ B
  intro b
  rw [act b]
  exact h b

end Q484.Signed
