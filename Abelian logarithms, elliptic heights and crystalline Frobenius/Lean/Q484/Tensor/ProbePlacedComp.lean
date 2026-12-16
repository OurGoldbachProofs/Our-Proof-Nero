import Q484.Spectral.PlacedOrdinary

namespace Q484.Tensor
open Q484.Spectral
noncomputable section
open scoped Classical

variable {R S I : Type}

def probePlacedCompEquiv (e : S → R) (g : I → S) (D : I → Type) (r : R) :
    incidenceBasis e (incidenceBasis g D) r ≃ incidenceBasis (e ∘ g) D r where
  toFun x i := x ⟨g i.val, i.property⟩ ⟨i.val, rfl⟩
  invFun y s i := y ⟨i.val, (congrArg e i.property).trans s.property⟩
  left_inv x := by
    funext s i
    rcases s with ⟨s, hs⟩
    rcases i with ⟨i, hi⟩
    change g i = s at hi
    subst s
    rfl
  right_inv _ := rfl

theorem probePlacedComp [Fintype R] [Fintype S] [Fintype I]
    (G : OrdinarySystem R) (e : S → R) (he : Function.Surjective e) (g : I → S)
    (D : I → Type) [∀ i, Fintype (D i)] (T : (∀ i, D i) → ℂ) :
    (G.placedOrdinary e he).placed g D T = G.placed (e ∘ g) D T := by
  unfold OrdinarySystem.placed
  rw [OrdinarySystem.placedOrdinary_value]
  unfold OrdinarySystem.placed
  exact G.relabel (D := incidenceBasis e (incidenceBasis g D))
    (E := incidenceBasis (e ∘ g) D) (probePlacedCompEquiv e g D)
    (incidenceTensor (e ∘ g) D T)

end
end Q484.Tensor
