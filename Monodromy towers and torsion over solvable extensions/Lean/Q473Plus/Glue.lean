import Q473Plus.Filtered
import Q473.Limit.Diagonal

namespace Q473Plus
open Filter
variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]
variable {F : ℕ → AddSubgroup A} {G : ℕ → AddSubgroup B}

theorem glueFiltered (mono : Monotone F) (cover : ∀ x, ∃ h, x ∈ F h)
    (cover' : ∀ y, ∃ h, y ∈ G h)
    (e : ∀ h, F h ≃+ G h)
    (coh : ∀ i j (x : F i) (y : F j), x.val = y.val →
      (e i x).val = (e j y).val) :
    Nonempty (FilteredEquiv F G) := by
  classical
  choose h hh using cover
  let f : A → B := fun x => (e (h x) ⟨x,hh x⟩).val
  have eval : ∀ i (x : F i), f x.val = (e i x).val :=
    fun i x => coh _ i ⟨x.val,hh x.val⟩ x rfl
  have together : ∀ x y : A, ∃ i, x ∈ F i ∧ y ∈ F i :=
    fun x y => ⟨max (h x) (h y), mono (le_max_left _ _) (hh x), mono (le_max_right _ _) (hh y)⟩
  have inject : Function.Injective f := by
    intro x y hxy
    obtain ⟨i,hx,hy⟩ := together x y
    exact congrArg Subtype.val ((e i).injective (a₁ := ⟨x,hx⟩) (a₂ := ⟨y,hy⟩)
      (Subtype.ext ((eval i ⟨x,hx⟩).symm.trans (hxy.trans (eval i ⟨y,hy⟩)))))
  have surj : Function.Surjective f := by
    intro y
    obtain ⟨i,hy⟩ := cover' y
    obtain ⟨u,hu⟩ := (e i).surjective ⟨y,hy⟩
    exact ⟨u.val,(eval i u).trans (congrArg Subtype.val hu)⟩
  have add : ∀ x y, f (x+y) = f x + f y := by
    intro x y
    obtain ⟨i,hx,hy⟩ := together x y
    exact (eval i (⟨x,hx⟩ + ⟨y,hy⟩)).trans
      ((congrArg Subtype.val (map_add (e i) ⟨x,hx⟩ ⟨y,hy⟩)).trans
        (congrArg₂ (· + ·) (eval i ⟨x,hx⟩).symm (eval i ⟨y,hy⟩).symm))
  refine ⟨⟨AddEquiv.ofBijective (AddMonoidHom.mk' f add) ⟨inject,surj⟩, ?_⟩⟩
  intro i x
  change f x ∈ G i ↔ x ∈ F i
  constructor
  · intro hx
    obtain ⟨u,hu⟩ := (e i).surjective ⟨f x,hx⟩
    exact inject ((eval i u).trans (congrArg Subtype.val hu)) ▸ u.property
  · intro hx
    exact (eval i ⟨x,hx⟩).symm ▸ (e i ⟨x,hx⟩).property

end Q473Plus
