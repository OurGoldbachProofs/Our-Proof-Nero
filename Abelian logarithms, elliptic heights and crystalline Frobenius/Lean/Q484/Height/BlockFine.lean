import Q484.Height.Regulator
import Q484.Height.Root

namespace Q484.Height
open MvPolynomial

variable {K L ι κ : Type*} [Field K] [Field L] [Algebra K L]

/-- Lines 2354–2366. The ordered representatives of an unordered pair
are the indices in the marked formula. The coefficient b₂/12 may vary between blocks. -/
theorem block_fine_joint (q t : ι → L) (g h : κ → L)
    (i j : κ → ι) (b : κ → K)
    (formula : ∀ z, h z = g z - t (i z) * q (j z) -
      algebraMap K L (b z) * q (i z) * q (j z))
    (marked : AlgebraicIndependent K (Sum.elim (Sum.elim q t) g)) :
    AlgebraicIndependent K (Sum.elim q h) := by
  let p : κ → MvPolynomial (ι ⊕ ι) K := fun z =>
    X (Sum.inr (i z)) * X (Sum.inl (j z)) +
      C (b z) * X (Sum.inl (i z)) * X (Sum.inl (j z))
  have e : (fun z => g z - aeval (Sum.elim q t) (p z)) = h := by
    funext z
    simp [p, formula z, sub_add_eq_sub_sub]
  have all := jointTranslate (Sum.elim q t) g p marked
  rw [e] at all
  let f : ι ⊕ κ → (ι ⊕ ι) ⊕ κ :=
    Sum.elim (fun x => Sum.inl (Sum.inl x)) Sum.inr
  have hf : Function.Injective f := by
    rintro (a | a) (b' | b') <;> simp [f]
  have eq : (Sum.elim (Sum.elim q t) h) ∘ f = Sum.elim q h := by
    funext z
    cases z <;> rfl
  rw [← eq]
  exact all.comp f hf

end Q484.Height
