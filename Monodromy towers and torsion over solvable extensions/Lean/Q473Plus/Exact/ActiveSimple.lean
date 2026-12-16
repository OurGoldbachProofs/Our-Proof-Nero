import Q473Plus.Exact.BlockSpan
open Module
namespace Q473Plus.Exact
variable {F V J A : Type*} [Field F] [AddCommGroup V] [Module F V]

theorem active_simple (v : J → V) (act : A → Module.End F V)
    (W : Submodule F V) (target : V) (mem : target ∈ W)
    (simple : ∀ M : Submodule F V, M ≤ W → (∀ a x, x ∈ M → act a x ∈ M) →
      M = ⊥ ∨ M = W)
    (nonzero : ∃ x ∈ W, x ∈ Submodule.span F (Set.range v) ∧ x ≠ 0)
    (stable : ∀ a x, x ∈ W → act a x ∈ W)
    (closed : ∀ a j, act a (v j) ∈ Submodule.span F (Set.range v)) :
    target ∈ Submodule.span F (Set.range v) := by
  let S := Submodule.span F (Set.range v)
  have inv (a : A) : S ≤ S.comap (act a) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact closed a j
  have h := simple (W ⊓ S) inf_le_left (fun a x hx => ⟨stable a x hx.1,inv a hx.2⟩)
  rcases h with bot | eq
  · obtain ⟨x,hx,hs,ne⟩ := nonzero
    have hm : x ∈ W ⊓ S := ⟨hx,hs⟩
    rw [bot,Submodule.mem_bot] at hm
    exact (ne hm).elim
  · exact (show target ∈ W ⊓ S by rw [eq]; exact mem).2

theorem block_stable {I : Type*} (b : I → Module.End F V) (act : A → Module.End F V)
    (ideal : ∀ a i, act a * b i - b i * act a ∈ Submodule.span F (Set.range b))
    (x : J → V) (invariant : ∀ a j, act a (x j) ∈ Submodule.span F (Set.range x)) :
    ∀ a (j : I × J), act a (b j.1 (x j.2)) ∈
      Submodule.span F (Set.range fun t : I × J => b t.1 (x t.2)) := by
  let S := Submodule.span F (Set.range fun t : I × J => b t.1 (x t.2))
  intro a j
  have h : Submodule.span F (Set.range x) ≤ S.comap (b j.1) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    exact Submodule.subset_span ⟨(j.1,k),rfl⟩
  let ev : Module.End F V →ₗ[F] V :=
    { toFun := fun z => z (x j.2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have he : Submodule.span F (Set.range b) ≤ S.comap ev := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Submodule.subset_span ⟨(i,j.2),rfl⟩
  have mem : act a (b j.1 (x j.2)) - b j.1 (act a (x j.2)) ∈ S := he (ideal a j.1)
  exact (S.sub_mem_iff_left (show b j.1 (act a (x j.2)) ∈ S from h (invariant a j.2))).mp mem
end Q473Plus.Exact
