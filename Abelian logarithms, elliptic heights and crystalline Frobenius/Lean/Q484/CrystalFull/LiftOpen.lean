import Q484.CrystalFull.LiftScalar

namespace Q484.CrystalFull
open Filter

/-- Exclude finitely many bad inputs both upstairs and downstairs.
No bound on the sizes of fibres is used. -/
theorem extend_reduction_from_two_opens {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    [Infinite H] (r : G →+ H) (surj : Function.Surjective r)
    (a : AddMonoid.End G) (b : AddMonoid.End H)
    (U : Set G) (V : Set H) (hU : Uᶜ.Finite) (hV : Vᶜ.Finite)
    (eq : ∀ x ∈ U, r x ∈ V → r (a x) = b (r x)) :
    ∀ x, r (a x) = b (r x) := by
  apply reduction_of_dense_commutation r surj a b
  have hv : ∀ᶠ z in cofinite, z ∈ V := hV
  have hu : ∀ᶠ z in cofinite, z ∉ r '' Uᶜ := by
    change Set.Finite {z | ¬ z ∉ r '' Uᶜ}
    exact (hU.image r).subset (fun _ h => not_not.mp h)
  filter_upwards [hv,hu] with z hz good
  intro x hx
  subst z
  exact eq x (Classical.byContradiction fun h => good ⟨x,h,rfl⟩) hz

end Q484.CrystalFull


