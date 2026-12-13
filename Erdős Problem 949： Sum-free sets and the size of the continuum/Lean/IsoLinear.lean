import Mathlib

namespace E949.Iso

variable {X Y : Type*} [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]

/-- Both coordinate projections are injective on the partial graph. -/
def Clean (L : Set (X × Y)) : Prop :=
  ∀ a ∈ L, ∀ b ∈ L, (a.1 = b.1 ∨ a.2 = b.2) → a = b

private theorem recover {a b p : X} {r s : ℚ} (ne : r ≠ s)
    (eq : a + r • p = b + s • p) :
    (r-s)⁻¹ • (b + (-1 : ℚ) • a) = p := by
  have h : b + (-1 : ℚ) • a = (r-s) • p := by
    rw [neg_one_smul, sub_smul]
    calc
      _ = (b + s • p) - s • p - a := by abel
      _ = _ := by rw [← eq]; abel
  rw [h,smul_smul,inv_mul_cancel₀ (sub_ne_zero.mpr ne),one_smul]

theorem extend_line (L : Set (X × Y)) (zero : 0 ∈ L)
    (add : ∀ a ∈ L, ∀ b ∈ L, a+b ∈ L)
    (mul : ∀ a ∈ L, ∀ r : ℚ, r • a ∈ L) (clean : Clean L)
    (p : X × Y) (fresh : ∀ z ∈ L, z.1 ≠ p.1 ∧ z.2 ≠ p.2) :
    let K := {w | ∃ z ∈ L, ∃ r : ℚ, z+r • p = w}
    L ⊆ K ∧ p ∈ K ∧ (∀ a ∈ K, ∀ b ∈ K, a+b ∈ K) ∧
      (∀ a ∈ K, ∀ r : ℚ, r • a ∈ K) ∧ Clean K := by
  dsimp only
  refine ⟨fun z hz => ⟨z,hz,0,by simp⟩,⟨0,zero,1,by simp⟩,?_,?_,?_⟩
  · rintro _ ⟨a,ha,r,rfl⟩ _ ⟨b,hb,s,rfl⟩
    exact ⟨a+b,add a ha b hb,r+s,by rw [add_smul]; abel⟩
  · rintro _ ⟨a,ha,r,rfl⟩ s
    exact ⟨s • a,mul a ha s,s*r,by rw [smul_add,smul_smul]⟩
  · rintro _ ⟨a,ha,r,rfl⟩ _ ⟨b,hb,s,rfl⟩ eq
    by_cases ne : r = s
    · subst s
      have he : a = b := by
        apply clean a ha b hb
        rcases eq with h|h
        · exact Or.inl (add_right_cancel (show a.1 + r • p.1 = b.1 + r • p.1 from h))
        · exact Or.inr (add_right_cancel (show a.2 + r • p.2 = b.2 + r • p.2 from h))
      rw [he]
    · have h := fresh _ (mul _ (add b hb _ (mul a ha (-1))) (r-s)⁻¹)
      rcases eq with e|e
      · exact (h.1 (recover (a := a.1) (b := b.1) (p := p.1) ne e)).elim
      · exact (h.2 (recover (a := a.2) (b := b.2) (p := p.2) ne e)).elim

#print axioms extend_line
end E949.Iso
