import Q484.Rank.BaseAction

namespace Q484.Rank
open Q484.Geometry CategoryTheory
open scoped CategoryTheory.MonObj
noncomputable section
variable (A : AbelianVariety ℚ) (K : Type) [Field K] [CharZero K]

/-- Additive endomorphisms on geometric points represented by a regular
morphism from the base change to the original scheme over the ground field. -/
def geometricEndomorphisms : AddSubgroup (AddMonoid.End (A.pointsOver K)) where
  carrier := {s | ∃ u : schemePoints A.variety (baseOver A K),
    ∀ x : A.pointsOver K, s x = restrictPoints A.variety (baseSection A K x) u}
  zero_mem' := by
    refine ⟨0, fun x => ?_⟩
    exact (map_zero _).symm
  add_mem' := by
    rintro s t ⟨u, hu⟩ ⟨v, hv⟩
    refine ⟨u + v, fun x => ?_⟩
    change s x + t x = _
    rw [hu, hv, map_add]
  neg_mem' := by
    rintro s ⟨u, hu⟩
    refine ⟨-u, fun x => ?_⟩
    change -(s x) = _
    rw [hu, map_neg]

theorem rational_is_geometric (s : endRing A K) :
    s.val ∈ geometricEndomorphisms A K := by
  obtain ⟨f, _, hf⟩ := s.property
  refine ⟨Additive.ofMul ((baseUniversal A K).toMul ≫ f), fun x => ?_⟩
  rw [hf]
  change _ = Additive.ofMul (baseSection A K x ≫ (baseUniversal A K).toMul ≫ f)
  rw [← Category.assoc]
  exact congrArg (fun z : A.pointsOver K => Additive.ofMul (z.toMul ≫ f))
    (baseUniversal_apply A K x).symm

theorem geometric_end_continuous (s : AddMonoid.End (A.pointsOver K))
    (hs : s ∈ geometricEndomorphisms A K) :
    letI := baseTopology A K
    Continuous s := by
  obtain ⟨u, hu⟩ := hs
  have he : ⇑s = fun x => restrictPoints A.variety (baseSection A K x) u := funext hu
  rw [he]
  exact base_evaluation_continuous A K u

end
end Q484.Rank
