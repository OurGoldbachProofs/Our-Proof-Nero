import Q484.Signed.CMImages
import Q484.Height.Quadratic

namespace Q484.Signed
open Q484.Height

theorem cm_global_marked_images {I F L : Type*} {ι G : I → Type*}
    [Field F] [Field L] [Algebra F L] [CharZero L]
    [∀ i, AddCommGroup (G i)]
    (l μ : I → F) (n : I → ℕ) (hl : ∀ i, l i ≠ 0) (hn : ∀ i, (n i : F) ≠ 0)
    (q : ∀ i, G i →+ L) (h j : ∀ i, G i → L) (v : ∀ i, ι i → G i)
    (H : ∀ i, Sym2 (ι i) → L) (Q : (Σ i, ι i) → L) (J : Sym2 (Σ i, ι i) → L)
    (hq : ∀ i a, Q ⟨i,a⟩ = algebraMap F L (l i) * q i (v i a))
    (hH : ∀ i a b, H i s(a,b) = heightPolar (h i) (v i a) (v i b))
    (hJ : ∀ i a b, J s(⟨i,a⟩,⟨i,b⟩) = heightPolar (j i) (v i a) (v i b))
    (pull : ∀ i a b w, w = v i a ∨ w = v i b ∨ w = v i a + v i b →
      j i w = (n i : L) * h i w + algebraMap F L (l i) * algebraMap F L (μ i) * (q i w)^2)
    (hx : AlgebraicIndependent F (Sum.elim Q J)) :
    AlgebraicIndependent F (fun z : Σ i, ι i ⊕ Sym2 (ι i) =>
      Sum.elim (q z.1 ∘ v z.1) (H z.1) z.2) := by
  refine cm_marked_images l (fun i => (n i : F)) μ hl hn (fun i => q i ∘ v i)
    H Q J hq ?_ hx
  intro i a b
  rw [hH,hJ,map_natCast]
  simp only [heightPolar,Function.comp_apply,pull i a b _ (.inl rfl),
    pull i a b _ (.inr (.inl rfl)),pull i a b _ (.inr (.inr rfl)),map_add]
  ring

end Q484.Signed
