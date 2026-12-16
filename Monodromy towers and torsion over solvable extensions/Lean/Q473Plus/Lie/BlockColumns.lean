import Q473Plus.Lie.BlockChange
import Q473Plus.Lie.Sandwich

namespace Q473Plus.Lie.Nearby
open Matrix

theorem block_columns {R V L : Type} [CommRing R] [CommRing V] [IsDomain V]
    [Field L] [Algebra V L] [IsFractionRing V L] {d r : ℕ}
    (j : R →+* V) (β : Fin r → V) (S : Set (Matrix (Fin d) (Fin d) R))
    (δ : V) (P₀ Q₀ : Matrix (Fin d) (Fin d) L)
    (hp : ∀ a b, IsLocalization.IsInteger V (P₀ a b))
    (hq : ∀ a b, IsLocalization.IsInteger V (algebraMap V L δ * Q₀ a b))
    (inv : Q₀ * P₀ = 1)
    (rep : CommonRepeated (fun X : S =>
      P₀ * (X.val.map j).map (algebraMap V L) * Q₀)) :
    ∃ P Q : Matrix (Fin d) (Fin d) V, Q * P = δ • (1 : Matrix (Fin d) (Fin d) V) ∧
      ∀ f : Fin r → Fin r → Matrix (Fin d) (Fin d) R, (∀ k l, f k l ∈ S) →
        ∀ l, Repeated (P * columnBlock j β f l * Q) := by
  obtain ⟨P,Q,ident,transport⟩ := block_change δ P₀ Q₀ hp hq inv
  refine ⟨P,Q,ident,?_⟩
  intro f hf l
  apply transport
  refine block_combination P₀ Q₀ (fun k => (f k l).map j) ?_ β
  intro a b
  rcases rep a b with hz | ⟨s,t,he⟩
  · exact Or.inl fun k => hz ⟨f k l,hf k l⟩
  · exact Or.inr ⟨s,t,fun k => he ⟨f k l,hf k l⟩⟩

end Q473Plus.Lie.Nearby
