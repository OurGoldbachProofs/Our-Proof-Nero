import Q473Plus.Effect.HomGenerators

namespace Q473Plus.Effect.ActionLists

open Isogeny

/-- A block contains all right module actions for one order and one
integer rank. Blocks of different ranks are processed separately. -/
structure Block where
  arity : ℕ
  rank : ℕ
  actions : List (Fin arity → Matrix (Fin rank) (Fin rank) ℤ)

def tables (blocks : List Block) : List HomTable :=
  blocks.flatMap fun b => b.actions.flatMap fun A =>
    b.actions.map fun B => HomGenerators.table A B

theorem contains {blocks : List Block} {b : Block} (hb : b ∈ blocks)
    {A B : Fin b.arity → Matrix (Fin b.rank) (Fin b.rank) ℤ}
    (ha : A ∈ b.actions) (hc : B ∈ b.actions) :
    HomGenerators.table A B ∈ tables blocks :=
  List.mem_flatMap.mpr ⟨b, hb, List.mem_flatMap.mpr ⟨A, ha, List.mem_map.mpr ⟨B, hc, rfl⟩⟩⟩

def degreeBound (blocks : List Block) (g : ℕ) : ℕ := isogenyBound (tables blocks) g

end Q473Plus.Effect.ActionLists
