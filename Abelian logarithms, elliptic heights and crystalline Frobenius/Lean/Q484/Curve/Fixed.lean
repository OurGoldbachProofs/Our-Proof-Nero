import Q484.Curve.Finite
import Q484.Curve.Integration

namespace Q484.Curve

open Module

variable {A : Type*} [AddCommGroup A]
  {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem fixed_columns (Γ : AddSubgroup A) (L : A →+ V) (k : Type*) [Field k]
    [Module k V] [FiniteDimensional k V] :
    ∃ S : Set A, S.Finite ∧ S ⊆ Γ ∧
      Submodule.span k (L '' S) = Submodule.span k (L '' (Γ : Set A)) := by
  classical
  let r := fun S : Set A => finrank k (Submodule.span k (L '' S))
  have grow : ∀ n : ℕ, ∀ S : Set A, S.Finite → S ⊆ Γ → finrank k V ≤ r S + n →
      ∃ T : Set A, T.Finite ∧ T ⊆ Γ ∧
        Submodule.span k (L '' T) = Submodule.span k (L '' (Γ : Set A)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro S hs hΓ hn
      by_cases h : ∀ x ∈ Γ, L x ∈ Submodule.span k (L '' S)
      · refine ⟨S, hs, hΓ, le_antisymm (Submodule.span_mono (Set.image_mono hΓ))
          (Submodule.span_le.mpr ?_)⟩
        rintro _ ⟨x, hx, rfl⟩
        exact h x hx
      push Not at h
      obtain ⟨x, hx, hmiss⟩ := h
      have inc : Submodule.span k (L '' S) ≤ Submodule.span k (L '' insert x S) :=
        Submodule.span_mono (Set.image_mono (Set.subset_insert _ _))
      have hg : r S < r (insert x S) := by
        by_contra! bad
        apply hmiss
        rw [Submodule.eq_of_le_of_finrank_le inc bad]
        exact Submodule.subset_span ⟨x, Set.mem_insert _ _, rfl⟩
      have hb : r (insert x S) ≤ finrank k V := Submodule.finrank_le _
      exact ih (n - 1) (by omega) (insert x S) (hs.insert x)
        (Set.insert_subset hx hΓ) (by omega)
  exact grow (finrank k V) ∅ Set.finite_empty (Set.empty_subset _) (by omega)

private theorem insert_columns (L : A →+ V) (k : Type*) [Field k] [Module k V]
    (S : Set A) (x : A) :
    Submodule.span k (L '' insert x S) =
      Submodule.span k (L '' S) ⊔ Submodule.span k {L x} := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨y, hy, rfl⟩
    rcases hy with rfl | hy
    · exact Submodule.mem_sup_right (Submodule.subset_span (by simp))
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨y, hy, rfl⟩)
  · refine sup_le (Submodule.span_mono (Set.image_mono (Set.subset_insert _ _))) ?_
    apply Submodule.span_mono
    intro z hz
    rw [Set.mem_singleton_iff.mp hz]
    exact ⟨x, Set.mem_insert _ _, rfl⟩

theorem transfer_fixed_columns {F W : Type*} [Field F] [AddCommGroup W] [Module F W]
    [FiniteDimensional F W] (Γ : AddSubgroup A) (L : A →+ V) (M : A →+ W)
    (rank : ∀ S : Set A, S.Finite →
      finrank K (Submodule.span K (L '' S)) = finrank F (Submodule.span F (M '' S)))
    (S : Set A) (hs : S.Finite) (hΓ : S ⊆ Γ)
    (base : Submodule.span K (L '' S) = Submodule.span K (L '' (Γ : Set A))) :
    Submodule.span F (M '' S) = Submodule.span F (M '' (Γ : Set A)) ∧
      logPreimage Γ L K = logPreimage Γ M F := by
  have h : ∀ x : A, L x ∈ Submodule.span K (L '' S) ↔
      M x ∈ Submodule.span F (M '' S) := by
    intro x
    have he := rank (insert x S) (hs.insert x)
    rw [insert_columns, insert_columns] at he
    rw [← augmented_le_iff, ← augmented_le_iff, he, rank S hs]
  have target : Submodule.span F (M '' S) = Submodule.span F (M '' (Γ : Set A)) := by
    refine le_antisymm (Submodule.span_mono (Set.image_mono hΓ)) (Submodule.span_le.mpr ?_)
    rintro _ ⟨x, hx, rfl⟩
    apply (h x).mp
    rw [base]
    exact Submodule.subset_span ⟨x, hx, rfl⟩
  refine ⟨target, ?_⟩
  ext x
  change L x ∈ Submodule.span K (L '' (Γ : Set A)) ↔ M x ∈ Submodule.span F (M '' (Γ : Set A))
  rw [← base, ← target]
  exact h x

end Q484.Curve
