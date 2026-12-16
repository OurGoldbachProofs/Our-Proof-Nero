import Q484.Crystal.GraphExtension

namespace Q484.Crystal
open MvPolynomial Filter

/-- Pull back a cofinite property by a homomorphism with finite zero fibre. -/
theorem graph_pullback_cofinite {G : Type*} [AddCommGroup G] (F : AddMonoid.End G)
    (hk : (F ⁻¹' {0} : Set G).Finite) {p : G → Prop}
    (hp : ∀ᶠ y in cofinite, p y) : ∀ᶠ x in cofinite, p (F x) := by
  change Set.Finite {y | ¬ p y} at hp
  change Set.Finite {x | ¬ p (F x)}
  have fibres (y : G) : {x | F x = y}.Finite := by
    by_cases hy : ∃ a, F a = y
    · obtain ⟨a, rfl⟩ := hy
      refine (hk.image (fun x => x + a)).subset ?_
      intro x hx
      refine ⟨x - a, ?_, sub_add_cancel x a⟩
      change F (x - a) = 0
      rw [map_sub, show F x = F a from hx, sub_self]
    · exact Set.finite_empty.subset (fun x hx => (hy ⟨x, hx⟩).elim)
  exact (hp.biUnion (fun y _ => fibres y)).subset
    (fun x hx => Set.mem_iUnion₂.mpr ⟨F x, hx, rfl⟩)

variable {k : Type*} [Field k] [DecidableEq k] (E : WeierstrassCurve.Affine k)
    (P Q : Bool → MvPolynomial Bool k) (F : AddMonoid.End E.Point)

theorem graph_zero_fibre_finite
    (h : ∀ᶠ x in cofinite, onGraph E P Q x (F x)) :
    (F ⁻¹' {0} : Set E.Point).Finite := by
  change Set.Finite {x | ¬ onGraph E P Q x (F x)} at h
  exact h.subset (fun _ hx hg => hg.2.2.1 hx)

theorem graph_twice_cofinite
    (h : ∀ᶠ x in cofinite, onGraph E P Q x (F x)) :
    ∀ᶠ x in cofinite, onGraph E P Q x (F x) ∧ onGraph E P Q (F x) (F (F x)) :=
  h.and (graph_pullback_cofinite F (graph_zero_fibre_finite E P Q F h) h)

end Q484.Crystal
