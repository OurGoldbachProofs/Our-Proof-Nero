import Q484.Criterion.MaskBlocks

namespace Q484.Criterion
noncomputable section

def EntryRange (digits : ℕ) (B : ℝ) (z : ℂ) : Prop :=
  ‖z‖ + 2 / (2 : ℝ)^digits ≤ B ∧ ‖z‖ ≤ 2^digits

abbrev EntryLabels (α : Type) (digits : ℕ) (B : ℝ) :=
  Bool ⊕ {f : α → ℂ // ∀ a, EntryRange digits B (f a)}

variable {α I J : Type} {digits : ℕ} {B : ℝ}

def entryMask : EntryLabels α digits B → Option Bool := Sum.elim some (fun _ => none)

def entryAssignment (a : α) : EntryLabels α digits B → ℂ :=
  Sum.elim (fun b => if b then 1 else 0) (fun f => f.val a)

theorem entryAssignment_fixed (a : α) (i : EntryLabels α digits B) (b : Bool)
    (h : entryMask i = some b) : entryAssignment a i = if b then 1 else 0 := by
  cases i with
  | inl c =>
    have he : c = b := Option.some.inj h
    subst c
    rfl
  | inr f => cases h

theorem entryAssignment_bound (a : α) (hb : 1 + 2 / (2 : ℝ)^digits ≤ B)
    (i : EntryLabels α digits B) : EntryRange digits B (entryAssignment a i) := by
  have h₁ : (1 : ℝ) ≤ 2^digits := one_le_pow₀ (by norm_num)
  cases i with
  | inl b =>
    change EntryRange digits B (if b then 1 else 0)
    cases b
    · simp only [EntryRange, Bool.false_eq_true, ↓reduceIte, norm_zero, zero_add]
      constructor <;> linarith
    · simpa [EntryRange] using And.intro hb h₁
  | inr f => exact f.property a

def entryMatrix (M : α → Matrix I J ℂ)
    (h : ∀ a i j, EntryRange digits B (M a i j)) : Matrix I J (EntryLabels α digits B) :=
  Matrix.of fun i j => .inr ⟨fun a => M a i j, fun a => h a i j⟩

@[simp] theorem entryMatrix_map (M : α → Matrix I J ℂ)
    (h : ∀ a i j, EntryRange digits B (M a i j)) (a : α) :
    (entryMatrix M h).map (entryAssignment a) = M a := rfl

end
end Q484.Criterion
