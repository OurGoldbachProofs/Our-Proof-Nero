import Q484.Height.BernardiCommon
import Q484.Height.BernardiCompact
import Q484.Height.BernardiVal

namespace Q484.Height

local instance bernardiOpenPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

/-- Index the finite family by the bad places and one distinguished
analytic place. The latter may also be a bad place. -/
theorem bernardi_open {G : Type*} [AddCommGroup G] [AddGroup.FG G]
    (bad : Finset Nat.Primes) (x : G → ℚ) (disc : G → Prop)
    (E : Option (↥bad) → Type*) [∀ p, AddCommGroup (E p)]
    [∀ p, TopologicalSpace (E p)] [∀ p, IsTopologicalAddGroup (E p)]
    [∀ p, CompactSpace (E p)]
    (f : ∀ p, G →+ E p) (U : ∀ p, AddSubgroup (E p))
    (hop : ∀ p, IsOpen (U p : Set (E p)))
    (small : ∀ A, f none A ∈ U none → disc A)
    (pole : ∀ p : ↥bad, ∀ A, A ≠ 0 → f (some p) A ∈ U (some p) →
      bernardiVal p.val.val (x A) < 0) :
    ∃ m : ℕ, 0 < m ∧ Module.IsTorsionFree ℤ (nsmulAddMonoidHom (α := G) m).range ∧
      (∀ A ∈ (nsmulAddMonoidHom (α := G) m).range, disc A) ∧
      (∀ p : Nat.Primes, p ∈ bad → ∀ A ∈ (nsmulAddMonoidHom (α := G) m).range,
        A ≠ 0 → bernardiVal p.val (x A) < 0) := by
  obtain ⟨m,hm,mem,tf⟩ := bernardi_common (fun p => (U p).comap (f p))
    (fun p => bernardi_comap_finiteIndex (f p) (U p) (hop p))
  refine ⟨m,hm,tf,fun A ha => small A (mem none ha),?_⟩
  intro p hp A ha hn
  exact pole ⟨p,hp⟩ A hn (mem (some ⟨p,hp⟩) ha)

end Q484.Height
