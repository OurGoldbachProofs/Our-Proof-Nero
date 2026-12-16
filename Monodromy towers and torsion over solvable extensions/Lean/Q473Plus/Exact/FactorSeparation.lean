import Q473Plus.Exact.BlockSpan
open Module Set
namespace Q473Plus.Exact
variable {F N I J V X : Type} [Field F] [DecidableEq I] [AddCommGroup V] [Module F V]

theorem factor_separation (w : J → V) (full : Submodule.span F (range w) = ⊤)
    (P : I → Module.End F V) (ev : X → I → V →ₗ[F] (N → F))
    (proj : ∀ x i l y, ev x l (P i y) = if l = i then ev x i y else 0)
    (i : I) (j : J) (x : X) :
    isolate i (ev x i (w j)) ∈ Submodule.span F
      (range fun a : J × X => fun l => ev a.2 l (w a.1)) := by
  let L := Submodule.span F (range fun a : J × X => fun l => ev a.2 l (w a.1))
  let f := LinearMap.pi (ev x)
  have h : Submodule.span F (range w) ≤ L.comap f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    exact Submodule.subset_span ⟨(k,x),rfl⟩
  have eq : isolate i (ev x i (w j)) = f (P i (w j)) := by
    funext l
    exact (proj x i l (w j)).symm
  rw [eq]
  exact h (show P i (w j) ∈ Submodule.span F (range w) by rw [full]; trivial)

theorem mixed_separation {K : Type} (w : J → V) (full : Submodule.span F (range w) = ⊤)
    (P : I → Module.End F V) (ev : X → I → V →ₗ[F] (N → F))
    (proj : ∀ x i l y, ev x l (P i y) = if l = i then ev x i y else 0)
    (v : K ⊕ (J × X) → I → N → F)
    (fixed : ∀ k i, isolate i (v (.inl k) i) ∈ Submodule.span F (range fun j => v (.inl j)))
    (cols : ∀ j x l, v (.inr (j,x)) l = ev x l (w j))
    (i : I) (k : K ⊕ (J × X)) :
    isolate i (v k i) ∈ Submodule.span F (range v) := by
  cases k with
  | inl k =>
    exact Submodule.span_mono (show range (fun j => v (.inl j)) ⊆ range v by
      rintro _ ⟨j,rfl⟩; exact ⟨.inl j,rfl⟩) (fixed k i)
  | inr t =>
    rcases t with ⟨j,x⟩
    rw [cols]
    apply Submodule.span_mono _ (factor_separation w full P ev proj i j x)
    rintro _ ⟨⟨k,y⟩,rfl⟩
    exact ⟨.inr (k,y),funext (cols k y)⟩
end Q473Plus.Exact
