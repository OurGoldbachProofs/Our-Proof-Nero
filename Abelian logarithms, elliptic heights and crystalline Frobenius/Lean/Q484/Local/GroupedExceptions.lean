import Mathlib

namespace Q484.Local
open Finset
open scoped Classical

variable {I G L : Type*} [AddCommGroup I] {t : G → ℕ}

/-- A test at a measuring place concerns all symbols simultaneously.
Restriction of an injective translate cannot increase the count. -/
theorem groupedExceptions (S : Finset I) (idx : I ≃ Σ g, Fin (t g))
    (repr : ∀ g, ∃ (x : I) (emb : Fin (t g) ↪ ↥S), ∀ i,
      x + (emb i).val = idx.symm ⟨g,i⟩)
    (good : L → I → Prop) (c : ℕ)
    (h : ∀ (l : L) x, (S.filter fun y => ¬ good l (x + y)).card ≤ c) :
    ∃ bad : ∀ g, L → Finset (Fin (t g)),
      (∀ g l, (bad g l).card ≤ c) ∧
      ∀ g l i, i ∉ bad g l → good l (idx.symm ⟨g,i⟩) := by
  let bad := fun (g : G) (l : L) => univ.filter fun i : Fin (t g) => ¬ good l (idx.symm ⟨g,i⟩)
  refine ⟨bad, ?_, ?_⟩
  · intro g l
    obtain ⟨x,e,he⟩ := repr g
    let map : Fin (t g) → I := fun i => (e i).val
    have inj : Function.Injective map := fun _ _ eq => e.injective (Subtype.ext eq)
    rw [← Finset.card_image_of_injective (bad g l) inj]
    refine (Finset.card_le_card ?_).trans (h l x)
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    refine mem_filter.mpr ⟨(e i).property, ?_⟩
    change ¬ good l (x + (e i).val)
    rw [he i]
    exact (mem_filter.mp hi).2
  · intro g l i hi
    by_contra hbad
    exact hi (mem_filter.mpr ⟨mem_univ _, hbad⟩)

end Q484.Local
