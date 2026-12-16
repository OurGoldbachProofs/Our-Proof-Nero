import Q473Plus.Effect.RankTables

namespace Q473Plus.Effect.RankTables

open Matrix

variable {i j r k : ℕ} {U V : Type*} [AddCommGroup U] [AddCommGroup V]

def joint (h : i + j = r) (E : U ≃+ (Fin i → ℤ)) (F : V ≃+ (Fin j → ℤ)) :
    (U × V) ≃+ (Fin r → ℤ) where
  toFun z := Sum.elim (E z.1) (F z.2) ∘ (indices h).symm
  invFun v := (E.symm (v ∘ indices h ∘ Sum.inl), F.symm (v ∘ indices h ∘ Sum.inr))
  left_inv z := by
    apply Prod.ext
    · change E.symm _ = z.1
      simp [Function.comp_def]
    · change F.symm _ = z.2
      simp [Function.comp_def]
  right_inv v := by
    funext t
    obtain ⟨s, rfl⟩ := (indices h).surjective t
    cases s <;> simp
  map_add' x y := by
    funext t
    obtain ⟨s, rfl⟩ := (indices h).surjective t
    cases s <;> simp

theorem joint_action {R : Type*} [Ring R] [Module R U] [Module R V]
    (h : i + j = r) (b : Fin k → R)
    (E : U ≃+ (Fin i → ℤ)) (F : V ≃+ (Fin j → ℤ))
    (A : Actions k i) (B : Actions k j)
    (hE : ∀ t x, E (b t • x) = A t *ᵥ E x)
    (hF : ∀ t y, F (b t • y) = B t *ᵥ F y)
    (t : Fin k) (z : U × V) :
    joint h E F (b t • z) = combine h A B t *ᵥ joint h E F z := by
  let v := Sum.elim (E z.1) (F z.2)
  have hm : combine h A B t *ᵥ joint h E F z =
      (fromBlocks (A t) 0 0 (B t) *ᵥ v) ∘ (indices h).symm := by
    funext x
    simp only [Matrix.mulVec, dotProduct, Function.comp_apply]
    rw [← Equiv.sum_comp (indices h)]
    simp [combine, joint, v]
  rw [hm, fromBlocks_mulVec, zero_mulVec, zero_mulVec, add_zero, zero_add]
  change Sum.elim (E (b t • z.1)) (F (b t • z.2)) ∘ (indices h).symm = _
  rw [hE, hF]
  rfl

end Q473Plus.Effect.RankTables
