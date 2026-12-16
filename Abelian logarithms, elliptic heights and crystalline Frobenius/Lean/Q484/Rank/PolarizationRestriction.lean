import Q484.Rank.Milne
import Q484.Rank.ProjectionOrbit

namespace Q484.Rank
open Q484.Geometry

variable {G I P Y : Type*} [Group G] [AddCommGroup P] [DistribMulAction G P]
    [AddCommGroup Y]

theorem finite_conjugates_of_rows [Finite I] (q : (I → P) →+ (I → P))
    (h : ∀ i, (Set.range (fun σ : G =>
      conjugateAdd σ ((detectorProjection i).comp q))).Finite) :
    (Set.range (fun σ : G => conjugateAdd σ q)).Finite := by
  let R (i : I) := Set.range (fun σ : G =>
    conjugateAdd σ ((detectorProjection i).comp q))
  let _ : ∀ i, Finite (R i) := fun i => (h i).to_subtype
  let rows : Set.range (fun σ : G => conjugateAdd σ q) → ∀ i, R i :=
    fun f i => ⟨(detectorProjection i).comp f.val, by
      obtain ⟨σ, hσ⟩ := f.property
      rw [← hσ]
      exact ⟨σ, rfl⟩⟩
  apply Finite.of_injective rows
  intro f g hfg
  apply Subtype.ext
  apply AddMonoidHom.ext
  intro x
  funext i
  exact congrArg (fun r : R i => r.val x) (congrFun hfg i)

/-- The restriction of the polarization to C is an isogeny. Its inverse
up to multiplication is built on points. The geometric input is descent
of multiplication through that isogeny, followed by composition with
the given polarization and the coordinate maps. -/
theorem polarization_restriction [Finite I] (C : AddSubgroup (I → P))
    (geometric : AddSubgroup ((I → P) →+ P)) (φ : (I → P) →+ Y)
    (hs : Function.Surjective (φ.comp C.subtype))
    (hf : Finite (φ.comp C.subtype).ker)
    (hfactor : ∀ n : ℕ, 0 < n → ∀ u : Y →+ C, (∀ a : C, u (φ a) = n • a) →
      ∀ i, (detectorProjection i).comp (C.subtype.comp (u.comp φ)) ∈ geometric)
    (horbit : ∀ f ∈ geometric, (Set.range (fun σ : G => conjugateAdd σ f)).Finite) :
    ∃ (n : ℕ) (q : (I → P) →+ (I → P)), 0 < n ∧
      (∀ y, q y ∈ C) ∧ (∀ y ∈ C, q y = n • y) ∧
      (Set.range (fun σ : G => conjugateAdd σ q)).Finite ∧
      ∀ i, (detectorProjection i).comp q ∈ geometric := by
  obtain ⟨n, u, hn, hu⟩ := inverse_multiple (φ.comp C.subtype) hs
  have hrow := hfactor n hn u hu
  refine ⟨n, C.subtype.comp (u.comp φ), hn, fun y => (u (φ y)).property, ?_,
    finite_conjugates_of_rows _ (fun i => horbit _ (hrow i)), hrow⟩
  intro y hy
  exact (congrArg C.subtype (hu ⟨y, hy⟩)).trans (map_nsmul C.subtype n ⟨y, hy⟩)

end Q484.Rank
