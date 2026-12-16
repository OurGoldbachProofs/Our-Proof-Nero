import Q484.Compression.BoxCount

namespace Q484.Smooth
open Q484.Compression

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

noncomputable def orbitEquiv (full : Finset σ) (m J : ℕ) (Λ : Type*) :
    (RetainedBox full m J × (↥full → Λ)) ≃
      (JetIndex (fullᶜ).card J × (↥full → Fin m × Λ)) where
  toFun x := ((retainedBoxEquiv full m J x.1).2,
    fun j => ((retainedBoxEquiv full m J x.1).1 j, x.2 j))
  invFun y := ((retainedBoxEquiv full m J).symm ((fun j => (y.2 j).1), y.1),
    fun j => (y.2 j).2)
  left_inv := by
    rintro ⟨a, b⟩
    exact Prod.ext ((retainedBoxEquiv full m J).symm_apply_apply a) rfl
  right_inv := by
    rintro ⟨a, b⟩
    simp only [Equiv.apply_symm_apply]

theorem orbitEquiv_apply (full : Finset σ) (m J : ℕ) (Λ : Type*)
    (x : RetainedBox full m J × (↥full → Λ)) :
    orbitEquiv full m J Λ x = ((retainedBoxEquiv full m J x.1).2,
      fun j => ((retainedBoxEquiv full m J x.1).1 j, x.2 j)) := rfl

end Q484.Smooth
