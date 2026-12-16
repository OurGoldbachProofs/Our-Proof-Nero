import Q473Plus.DifferenceTransport

namespace Q473Plus
open Q473.PrimeBridge Q473.DepthBridge Matrix Exact

variable {p : ℕ} [Fact p.Prime] {I J X Y G V : Type*} [AddCommGroup X] [AddCommGroup Y]
    [AddCommGroup V] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Group G] [DistribMulAction G X] [DistribMulAction G Y]

theorem difference_criterion (E : LayerCoordinates p I X) (f : (I → ℤ_[p]) →+ V)
    (inj : Function.Injective f) (A : G → V → V)
    (act : ∀ g v, f ((LayerCoordinates.representation G E g).val.transpose.mulVec v) = A g (f v))
    (h : ℕ) (v : I → ℤ_[p]) :
    v ∈ integralCoinvariants (LayerCoordinates.representation G E).range h ↔
      f v ∈ actionDifferences A h f.range := by
  rw [← difference_transport E f A act h]
  constructor
  · exact fun hv => ⟨v,hv,rfl⟩
  · rintro ⟨x,hx,e⟩
    exact inj e ▸ hx

theorem quotient_difference_criterion (E : LayerCoordinates p I X) (F : LayerCoordinates p J Y)
    (f : X →+ Y) (u : Y →+ X) (fu : ∀ y, f (u y) = p • y)
    (comm : ∀ g : G, ∀ x, f (g • x) = g • f x)
    (b : (I → ℤ_[p]) ≃+ V) (A : G → V → V)
    (act : ∀ g v, b ((LayerCoordinates.representation G E g).val.transpose.mulVec v) = A g (b v))
    (L : AddSubgroup V) (range : (b.toAddMonoidHom.comp (tatePull E F f)).range = L)
    (h : ℕ) (v : J → ℤ_[p]) :
    v ∈ integralCoinvariants (LayerCoordinates.representation G F).range h ↔
      b (tatePull E F f v) ∈ actionDifferences A h L := by
  subst L
  refine difference_criterion F (b.toAddMonoidHom.comp (tatePull E F f))
    (b.injective.comp (tatePull_injective E F f u fu)) A ?_ h v
  intro g w
  simp only [AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom,dual_natural E F f g (comm g),act]

end Q473Plus
