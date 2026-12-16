import Q473Plus.Lie.Growth
namespace Q473Plus.Lie
section
variable {K M : Type} [CommRing K] [AddCommGroup M] [Module K M]
    (B : M →ₗ[K] M →ₗ[K] M)

def stage (S : Set M) : ℕ → Set M
  | 0 => S
  | j+1 => stage S j ∪ {z | ∃ x ∈ stage S j, ∃ y ∈ stage S j, B x y = z}

theorem stage_le (S : Set M) (j : ℕ) : stage B S j ⊆ stage B S (j+1) := by
  rw [stage]
  exact Set.subset_union_left

theorem stage_closed (S : Set M) (j : ℕ)
    (eq : Submodule.span K (stage B S j) = Submodule.span K (stage B S (j+1))) :
    ∀ x ∈ Submodule.span K (stage B S j), ∀ y ∈ Submodule.span K (stage B S j),
      B x y ∈ Submodule.span K (stage B S j) := by
  let W := Submodule.span K (stage B S j)
  intro x hx y hy
  suffices h : W ≤ W.comap (B.flip y) from h hx
  apply Submodule.span_le.mpr
  intro u hu
  suffices h : W ≤ W.comap (B u) from h hy
  apply Submodule.span_le.mpr
  intro v hv
  change B u v ∈ Submodule.span K (stage B S j)
  rw [eq,stage]
  exact Submodule.subset_span (Or.inr ⟨u,hu,v,hv,rfl⟩)
end

variable {K M : Type} [Field K] [AddCommGroup M] [Module K M]
    (B : M →ₗ[K] M →ₗ[K] M)

theorem stable_stage [FiniteDimensional K M] (S : Set M) (N : ℕ)
    (dim : Module.finrank K M ≤ N) :
    ∀ x ∈ Submodule.span K (stage B S N), ∀ y ∈ Submodule.span K (stage B S N),
      B x y ∈ Submodule.span K (stage B S N) := by
  let W := fun j => Submodule.span K (stage B S j)
  have le (j : ℕ) : W j ≤ W (j+1) := Submodule.span_mono (stage_le B S j)
  have step (j : ℕ) (e : W j = W (j+1)) : W (j+1) = W (j+2) := by
    apply le_antisymm (le _) 
    apply Submodule.span_le.mpr
    rw [stage]
    rintro z (hz | ⟨x,hx,y,hy,rfl⟩)
    · exact Submodule.subset_span hz
    · have h := stage_closed B S j e
      change ∀ x ∈ W j, ∀ y ∈ W j, B x y ∈ W j at h
      rw [e] at h
      exact h _ (Submodule.subset_span hx) _ (Submodule.subset_span hy)
  have rank (j : ℕ) (ne : W j ≠ W (j+1)) : j+1 ≤ Module.finrank K (W (j+1)) := by
    induction j with
    | zero =>
      have lt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (le 0) ne)
      exact lt_of_le_of_lt (Nat.zero_le _) lt
    | succ j ih =>
      have lt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (le (j+1)) ne)
      have h := ih (fun e => ne (step j e))
      omega
  apply stage_closed
  by_contra h
  exact (Nat.not_succ_le_self N) ((rank N h).trans ((W (N+1)).finrank_le.trans dim))
end Q473Plus.Lie
