import Q473Plus.Effect.GeneralChart
import Q473Plus.Effect.JointGraph

namespace Q473Plus.Effect.Atlas.Joint
open UniformBombieriLang.BirationalTypes MvPolynomial

variable {R k L Ω : Type} [Field k] [CharZero k] [Field L] [Algebra k L]
  [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] {p n u m v : ℕ}

theorem general_chart
    (left : Test R (Fin p ⊕ Fin n ⊕ Fin u)) (right : Test R (Fin p ⊕ Fin m ⊕ Fin v))
    (a : Test R (Fin n)) (c : R → k) (one : R) (hone : c one = 1)
    {equiv : (Fin p → Ω) → (Fin p → Ω) → Prop}
    (hc : Separates equiv (relation left c)) (hp : Separates equiv (relation right c))
    (image : ∀ x : Fin n → Ω, a.holds c x → ∃ t, relation left c t x)
    (cover : ∀ (t : Fin p → Ω) x, relation left c t x → ∃ y, relation right c t y)
    (f : L →ₐ[k] Ω)
    (true_chart : ∀ t y, relation right c t y → ∀ W : IntermediateField k L,
      W.map f = IntermediateField.adjoin k (Set.range y) → GeneralType k W)
    (b : Basic R (Fin n)) (hb : b ∈ a.charts one)
    (z : Option (Fin n) → L)
    (hz : ∀ q ∈ inverseChart (b.eqs c) (b.invert.poly c), aeval z q = 0) :
    GeneralType k (IntermediateField.adjoin k (Set.range z)) := by
  let e := pack p n u m v
  exact Test.general_chart hc hp a (graph e left right) c one hone (source e) (target e)
    (total e left right c a image cover) (sound e left right c) f true_chart b hb z hz

end Q473Plus.Effect.Atlas.Joint
