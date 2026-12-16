import Q473Plus.Exact.FactorSeparation
open Module Set
namespace Q473Plus.Exact
variable {F N J K V X : Type} [Field F] [AddCommGroup V] [Module F V]
theorem phase_image (w : J → V) (span : Submodule.span F (range w) = ⊤)
    (v : K ⊕ (J × X) → N → F) (ev : X → V →ₗ[F] (N → F))
    (cols : ∀ j x, v (.inr (j,x)) = ev x (w j)) (x : X) (y : V) :
    ev x y ∈ Submodule.span F (range v) := by
  have le : Submodule.span F (range w) ≤ (Submodule.span F (range v)).comap (ev x) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j,rfl⟩
    exact Submodule.subset_span ⟨.inr (j,x),cols j x⟩
  exact le (show y ∈ Submodule.span F (range w) by rw [span]; trivial)

theorem phase_image_stable [Fintype X] (w : J → V) (span : Submodule.span F (range w) = ⊤)
    (v : K ⊕ (J × X) → N → F) (ev : X → V →ₗ[F] (N → F))
    (cols : ∀ j x, v (.inr (j,x)) = ev x (w j))
    (a : Module.End F (N → F))
    (fixed : ∀ k, a (v (.inl k)) ∈ Submodule.span F (range fun l => v (.inl l)))
    (bracket : ∀ x y, ∃ z : V, ∃ c : X → F,
      a (ev x y) = ev x z + ∑ t, c t • ev t y) :
    ∀ k, a (v k) ∈ Submodule.span F (range v) := by
  rintro (k|⟨j,x⟩)
  · exact Submodule.span_mono (show range (fun l => v (.inl l)) ⊆ range v by
      rintro _ ⟨l,rfl⟩; exact ⟨.inl l,rfl⟩) (fixed k)
  · obtain ⟨z,c,h⟩ := bracket x (w j)
    rw [cols,h]
    apply Submodule.add_mem _ (phase_image w span v ev cols x z)
    exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _
      (phase_image w span v ev cols t (w j))

theorem phase_image_nonzero [Fintype X] (w : J → V) (span : Submodule.span F (range w) = ⊤)
    (v : K ⊕ (J × X) → N → F) (ev : X → V →ₗ[F] (N → F))
    (cols : ∀ j x, v (.inr (j,x)) = ev x (w j))
    (W : Submodule F (N → F))
    (moves : (∃ x ∈ W, x ∈ Submodule.span F (range fun k => v (.inl k)) ∧ x ≠ 0) ∨
      ∃ (y : V) (c : X → F), (∑ t, c t • ev t y) ∈ W ∧ (∑ t, c t • ev t y) ≠ 0) :
    ∃ x ∈ W, x ∈ Submodule.span F (range v) ∧ x ≠ 0 := by
  rcases moves with ⟨x,hx,h,ne⟩ | ⟨y,c,h,ne⟩
  · exact ⟨x,hx,Submodule.span_mono (show range (fun l => v (.inl l)) ⊆ range v by
      rintro _ ⟨l,rfl⟩; exact ⟨.inl l,rfl⟩) h,ne⟩
  · exact ⟨_,h,Submodule.sum_mem _ (fun t _ => Submodule.smul_mem _ _
      (phase_image w span v ev cols t y)),ne⟩
end Q473Plus.Exact
