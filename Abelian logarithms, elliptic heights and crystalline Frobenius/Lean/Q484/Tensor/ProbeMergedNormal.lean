import Q484.Tensor.ProbePlacedComp
import Q484.Spectral.ImageTarget

namespace Q484.Tensor
open Q484.Spectral Real
open scoped Classical
noncomputable section

variable {S R : Type} [Fintype S] [Fintype R]

theorem probeMergedNormal (T : ImageTarget) (y : R → T.Y)
    (e : S → R) (he : Function.Surjective e) (H : OrdinarySystem R)
    (t : ℝ) (ht : 0 ≤ t)
    (placed : ∀ (I : Type) [Fintype I] (g : I → R) (D : I → Type)
      [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ), V ≠ 0 →
        T.cost I (y ∘ g) D V = t * (log (H.placed g D V) / log 2)) :
    ∃ (Q : OrdinarySystem S) (a : ℝ), 0 ≤ a ∧
      (∀ (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ), V ≠ 0 →
        T.cost S (y ∘ e) D V = a * (log (Q.value D V) / log 2)) ∧
      ∀ (I : Type) [Fintype I] (g : I → S) (D : I → Type)
        [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ), V ≠ 0 →
        T.cost I ((y ∘ e) ∘ g) D V = a * (log (Q.placed g D V) / log 2) := by
  refine ⟨H.placedOrdinary e he, t, ht, placed S e, ?_⟩
  intro I _ g D _ V hV
  rw [probePlacedComp H e he g D V]
  exact placed I (e ∘ g) D V hV

theorem probeRangeNormal (T : ImageTarget) (x : S → T.Y)
    [Fintype ↥(Set.range x)] (H : OrdinarySystem ↥(Set.range x))
    (t : ℝ) (ht : 0 ≤ t)
    (placed : ∀ (I : Type) [Fintype I] (g : I → ↥(Set.range x)) (D : I → Type)
      [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ), V ≠ 0 →
        T.cost I (Subtype.val ∘ g) D V = t * (log (H.placed g D V) / log 2)) :
    ∃ (Q : OrdinarySystem S) (a : ℝ), 0 ≤ a ∧
      (∀ (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ), V ≠ 0 →
        T.cost S x D V = a * (log (Q.value D V) / log 2)) ∧
      ∀ (I : Type) [Fintype I] (g : I → S) (D : I → Type)
        [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ), V ≠ 0 →
        T.cost I (x ∘ g) D V = a * (log (Q.placed g D V) / log 2) := by
  let e : S → ↥(Set.range x) := fun i => ⟨x i,i,rfl⟩
  have he : Function.Surjective e := by
    rintro ⟨_,i,rfl⟩
    exact ⟨i,rfl⟩
  exact probeMergedNormal T Subtype.val e he H t ht placed

end
end Q484.Tensor
