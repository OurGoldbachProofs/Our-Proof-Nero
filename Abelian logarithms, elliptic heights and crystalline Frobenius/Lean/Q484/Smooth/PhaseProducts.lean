import Q484.Smooth.ProdPhase

namespace Q484.Smooth

variable {A E V : Type*} [Fintype A] [AddCommGroup E] [Module ℂ E]
  [AddCommGroup V] [Module ℂ V] {k : ℕ}

noncomputable def phaseProducts (l : A → Fin k → (E →ₗ[ℂ] ℂ)) (v : A → V) :
    MultilinearMap (RingHom.id ℂ) (fun _ : Fin k => E) V :=
  ∑ a, (prodPhase (k := k) (v a)).compLinearMap (l a)

@[simp] theorem phaseProducts_apply (l : A → Fin k → (E →ₗ[ℂ] ℂ))
    (v : A → V) (z : Fin k → E) :
    phaseProducts l v z = ∑ a, (∏ j, l a j (z j)) • v a := by
  unfold phaseProducts
  rw [MultilinearMap.sum_apply]
  rfl

end Q484.Smooth
