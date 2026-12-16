import Q473Plus.Effect.MIT04
import Q473Plus.Effect.BranchFields
namespace Q473Plus.Effect.Atlas
open UniformBombieriLang.BirationalTypes MvPolynomial

variable {R k L Ω P β : Type} [Field k] [CharZero k] [Field L] [Algebra k L]
  [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] {n r : ℕ}

theorem Test.general_chart
    {equiv : P → P → Prop} {codes : P → (Fin n → Ω) → Prop}
    {points : P → (β → Ω) → Prop}
    (hc : Separates equiv codes) (hp : Separates equiv points)
    (a : Test R (Fin n)) (graph : Test R (Fin r))
    (c : R → k) (one : R) (hone : c one = 1)
    (source : Fin n → Fin r) (target : β → Fin r)
    (total : ∀ x : Fin n → Ω, a.holds c x →
      ∃ w : Fin r → Ω, graph.holds c w ∧ w ∘ source = x)
    (sound : ∀ v : Fin r → Ω, graph.holds c v →
      ∃ p, codes p (v ∘ source) ∧ points p (v ∘ target))
    (f : L →ₐ[k] Ω)
    (true_chart : ∀ p y, points p y → ∀ W : IntermediateField k L,
      W.map f = IntermediateField.adjoin k (Set.range y) → GeneralType k W)
    (b : Basic R (Fin n)) (hb : b ∈ a.charts one)
    (z : Option (Fin n) → L)
    (hz : ∀ p ∈ inverseChart (b.eqs c) (b.invert.poly c), aeval z p = 0) :
    GeneralType k (IntermediateField.adjoin k (Set.range z)) := by
  have h : f ∘ z ∈ closedPoints (b.eqs c) (b.invert.poly c) := by
    intro p h
    change aeval (fun i => f (z i)) p = 0
    rw [← comp_aeval_apply, hz p h, map_zero]
  have gt := Test.all_closed_fields hc hp a graph c one hone source target total sound
    (fun U => ∀ W : IntermediateField k L, W.map f = U → GeneralType k W)
    true_chart b hb (f ∘ z) h
  exact gt _ (by rw [IntermediateField.adjoin_map, Set.range_comp])

end Q473Plus.Effect.Atlas
