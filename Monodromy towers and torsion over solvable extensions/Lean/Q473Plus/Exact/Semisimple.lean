import Q473Plus.Exact.PerfectAlgebra
import Q473Plus.Exact.Restriction

namespace Q473Plus.Exact
attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {G K V J : Type*} [Group G] [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem semisimpleRestriction (ρ : G →* Module.End K V) (H : Subgroup G) [H.Normal]
    (W : J → Submodule K V) (dec : ⨆ j, W j = ⊤)
    (simple : ∀ j, simpleUnder ρ ⊤ (W j))
    (S : LieSubalgebra K (Module.End K V))
    (perfect : S.toSubmodule ≤ Submodule.span K
      {z | ∃ a ∈ S, ∃ b ∈ S, a*b-b*a = z})
    (same : ∀ T, invariantSet S T ↔ stableUnder ρ H T) :
    LieAlgebra.HasTrivialRadical K S := by
  choose U hu he using fun j => restrictionOrbit ρ H (W j) (simple j)
  let X := fun t : J × G => (U t.1).map (ρ t.2)
  have all (t : J × G) : simpleUnder ρ H (X t) := hu t.1 t.2
  have span : ⨆ t, X t = ⊤ := by
    apply eq_top_iff.mpr
    rw [← dec]
    apply iSup_le
    intro j
    rw [he j]
    exact iSup_le fun g => le_iSup X (j,g)
  exact perfectAlgebra S perfect X span (fun t => (all t).1)
    (fun t => (same _).mpr (all t).2.1)
    (fun t T h n inv => (all t).2.2 _ h n ((same _).mp inv))

end Q473Plus.Exact

