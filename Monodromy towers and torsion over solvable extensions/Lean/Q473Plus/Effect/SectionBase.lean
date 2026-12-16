import Q473Plus.Effect.SectionStageSearch
namespace Q473Plus.Effect
open scoped Pointwise
variable {K R S : Type} [Field K] [CommRing R] [Algebra K R] [Field S] [Algebra K S]
    {l n b : ℕ}

theorem section_base (L : ℤ × ℤ → Submodule K R)
    (unit : (1 : R) ∈ L (0,0)) (mul : ∀ d e, L d * L e ≤ L (d+e))
    (H : Fin l → R) (h : ∀ i, H i ∈ L (1,0)) (P : Fin n → R)
    (span : L (b,0) = Submodule.span K (Set.range P)) (g : R →ₐ[K] S) :
    (Submodule.span K (Set.range (g ∘ H)))^b ≤ Submodule.span K (Set.range (g ∘ P)) := by
  rw [Submodule.span_pow,← word_range,Submodule.span_le]
  rintro _ ⟨w,rfl⟩
  have hp := section_product L unit mul Finset.univ (H ∘ w) (1,0) (fun i => h (w i))
  rw [Finset.card_univ,Fintype.card_fin,show b • ((1:ℤ),(0:ℤ)) = ((b:ℤ),0) by
    ext <;> simp,span] at hp
  have e : Set.range (g ∘ P) = g.toLinearMap '' Set.range P := Set.range_comp _ _
  rw [e,← Submodule.map_span]
  exact ⟨_,hp,by change g (∏ i, H (w i)) = _; rw [map_prod]; rfl⟩

theorem rational_nonzero {X Ω : Type} [Field Ω] [Algebra K Ω]
    (rational : X → Prop) (ev : {x // rational x} → R →ₐ[K] K)
    (geom : X → R →ₐ[K] Ω)
    (compat : ∀ x : {x // rational x}, ∀ u, geom x.val u = algebraMap K Ω (ev x u))
    (H : Fin l → R) (base : ∀ x, ∃ i, geom x (H i) ≠ 0) :
    ∀ x : {x // rational x}, ∃ i, ev x (H i) ≠ 0 := by
  intro x
  obtain ⟨i,h⟩ := base x.val
  exact ⟨i,fun e => h (by rw [compat x,e,map_zero])⟩
end Q473Plus.Effect
