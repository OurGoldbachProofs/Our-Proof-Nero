import Q484.Rank.ProjectionOrbit

namespace Q484.Rank

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G]

theorem finite_orbit_baire (a : G → X → X) (h1 : ∀ x, a 1 x = x)
    (hm : ∀ g h x, a g (a h x) = a (g*h) x) (x : X)
    (hc : IsClosed {g : G | a g x = x})
    (ho : (Set.range (fun g => a g x)).Countable) :
    (Set.range (fun g => a g x)).Finite := by
  classical
  let R := Set.range (fun g => a g x)
  let _ : Countable R := ho.to_subtype
  let F (r : R) := {g : G | a g x = r.val}
  have closed (r : R) : IsClosed (F r) := by
    obtain ⟨g, hg⟩ := r.property
    have eq : F r = (fun t => g⁻¹ * t) ⁻¹' {u : G | a u x = x} := by
      ext t
      change a t x = r.val ↔ a (g⁻¹ * t) x = x
      rw [← hg, ← hm]
      constructor
      · intro h
        rw [h, hm, inv_mul_cancel, h1]
      · intro h
        simpa only [hm, mul_inv_cancel_left] using congrArg (a g) h
    rw [eq]
    exact hc.preimage (continuous_const.mul continuous_id)
  have cov : ⋃ r, F r = Set.univ := by
    apply Set.eq_univ_of_forall
    intro g
    exact Set.mem_iUnion.mpr ⟨⟨_, g, rfl⟩, rfl⟩
  obtain ⟨r, t, ht⟩ := nonempty_interior_of_iUnion_of_closed closed cov
  let U (g : G) := (fun y => g⁻¹ * y) ⁻¹' interior (F r)
  have op (g : G) : IsOpen (U g) :=
    isOpen_interior.preimage (continuous_const.mul continuous_id)
  have cover : Set.univ ⊆ ⋃ g, U g := by
    intro y _
    refine Set.mem_iUnion.mpr ⟨y * t⁻¹, ?_⟩
    change (y * t⁻¹)⁻¹ * y ∈ interior (F r)
    simpa [mul_assoc] using ht
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U op cover
  apply ((s.finite_toSet).image (fun g => a g r.val)).subset
  rintro _ ⟨y, rfl⟩
  obtain ⟨g, hg, hy⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ y))
  have he : a (g⁻¹ * y) x = r.val := interior_subset hy
  refine ⟨g, hg, ?_⟩
  change a g r.val = a y x
  rw [← he, hm, mul_inv_cancel_left]

theorem finite_conjugateAdd_baire [AddCommGroup X] [DistribMulAction G X]
    (q : AddMonoid.End X)
    (hc : IsClosed {g : G | conjugateAdd g q = q})
    (ho : (Set.range (fun g : G => conjugateAdd g q)).Countable) :
    (Set.range (fun g : G => conjugateAdd g q)).Finite :=
  finite_orbit_baire (fun g : G => fun f : X →+ X => conjugateAdd g f)
    conjugateAdd_one conjugateAdd_mul q hc ho

end Q484.Rank
