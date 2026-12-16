import Mathlib

open Set TopologicalSpace

namespace Q473Plus.Cad

variable {C S X : Type*} [TopologicalSpace C] [NoetherianSpace C]
  [TopologicalSpace S] [IrreducibleSpace S]

theorem dominant_incidence (cfg : X → C) (pt : X → S) (dense : DenseRange pt) :
    ∃ Z : Closeds C, IsIrreducible (Z : Set C) ∧
      ∀ U : Set C, IsOpen U → ((Z : Set C) ∩ U).Nonempty →
        Dense (pt '' (cfg ⁻¹' ((Z : Set C) ∩ U))) := by
  let D := fun W : Set C => Dense (pt '' (cfg ⁻¹' W))
  have split (W U V : Set C) (h : D W) (cov : W ⊆ U ∪ V) :
      D (W ∩ U) ∨ D (W ∩ V) := by
    apply Or.imp (fun a x => a (mem_univ x)) (fun b x => b (mem_univ x))
      ((isPreirreducible_iff_isClosed_union_isClosed.mp
        (PreirreducibleSpace.isPreirreducible_univ (X := S)))
        (closure (pt '' (cfg ⁻¹' (W ∩ U)))) (closure (pt '' (cfg ⁻¹' (W ∩ V))))
        isClosed_closure isClosed_closure ?_)
    intro x _
    rw [← closure_union]
    refine closure_mono ?_ (h x)
    rintro _ ⟨y,hy,rfl⟩
    rcases cov hy with hu | hv
    · exact Or.inl ⟨y,⟨hy,hu⟩,rfl⟩
    · exact Or.inr ⟨y,⟨hy,hv⟩,rfl⟩
  let F : Set (Closeds C) := {Z | D (Z : Set C)}
  have hf : F.Nonempty := by
    refine ⟨⊤, ?_⟩
    change Dense (pt '' (cfg ⁻¹' (univ : Set C)))
    simpa only [preimage_univ, image_univ] using (show Dense (range pt) from dense)
  let Z := wellFounded_lt.min F hf
  have hz : D (Z : Set C) := wellFounded_lt.min_mem F hf
  have small (T : Closeds C) (hlt : T < Z) : ¬ D (T : Set C) :=
    fun ht => wellFounded_lt.not_lt_min F ht hlt
  refine ⟨Z, ⟨?_, ?_⟩, ?_⟩
  · obtain ⟨x,hx⟩ := Dense.nonempty hz
    obtain ⟨y,hy,_⟩ := hx
    exact ⟨cfg y,hy⟩
  · rw [isPreirreducible_iff_isClosed_union_isClosed]
    intro U V hu hv cov
    by_contra! h
    exact (split _ U V hz cov).elim
      (small (Z ⊓ ⟨U,hu⟩) (inf_lt_left.mpr h.1))
      (small (Z ⊓ ⟨V,hv⟩) (inf_lt_left.mpr h.2))
  · rintro U hu ⟨u,hz',hu'⟩
    apply (split _ U Uᶜ hz (by simp)).resolve_right
    exact small (Z ⊓ ⟨Uᶜ,hu.isClosed_compl⟩)
      (inf_lt_left.mpr (fun h => (show u ∉ U from h hz') hu'))

end Q473Plus.Cad
