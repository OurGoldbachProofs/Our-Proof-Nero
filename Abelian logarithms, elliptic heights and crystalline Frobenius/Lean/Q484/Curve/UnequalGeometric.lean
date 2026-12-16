import Q484.Curve.UnequalOrbit
import Q484.Curve.UnequalFixed

namespace Q484.Curve
open Q484.Geometry Q484.Rank
open scoped CategoryTheory.MonObj
local notation "Ω" => AlgebraicClosure ℚ

theorem finite_geometric_block_action (A : AbelianVariety ℚ)
    {B : Type*} [Ring B] [Algebra ℚ B] [FiniteDimensional ℚ B]
    (G : Subgroup (B ≃ₐ[ℚ] B))
    (e : TensorProduct ℤ ℚ ↥(geometricEndomorphisms A Ω) ≃ₗ[ℚ] B)
    (action : ∀ τ : G, ∃ σ : Ω ≃ₐ[ℚ] Ω, ∀ s : ↥(geometricEndomorphisms A Ω),
      τ.val (e (rationalTensor _ s)) =
        e (rationalTensor _ ⟨conjugateAdd σ s.val,geometric_end_stable A Ω σ s.val s.property⟩)) :
    Finite G := by
  have : Countable Ω := by
    let R (p : Polynomial ℚ) := {x : Ω | x ∈ p.aroots Ω}
    have hc : (⋃ p, R p).Countable := Set.countable_iUnion fun p =>
      (Multiset.finite_toSet (p.aroots Ω)).countable
    apply Set.countable_univ_iff.mp
    apply hc.mono
    intro x _
    obtain ⟨p, hp, hx⟩ := Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x
    exact Set.mem_iUnion.mpr ⟨p, Polynomial.mem_aroots.mpr ⟨hp, hx⟩⟩
  have := Q484.Spread.geometric_countable A Ω
  apply finite_integral_block_action G e
  intro s
  let J := Set.range (fun σ : Ω ≃ₐ[ℚ] Ω => conjugateAdd σ s.val)
  letI : Fintype J := (geometric_conjugacy_finite A Ω s.val s.property).fintype
  have hj (j : J) : j.val ∈ geometricEndomorphisms A Ω := by
    obtain ⟨x,σ,rfl⟩ := j
    exact geometric_end_stable A Ω σ s.val s.property
  apply (Set.finite_range (fun j : J =>
    e (rationalTensor (geometricEndomorphisms A Ω) ⟨j.val,hj j⟩))).subset
  rintro _ ⟨τ,rfl⟩
  obtain ⟨σ,hσ⟩ := action τ
  exact ⟨⟨_,σ,rfl⟩,(hσ s).symm⟩

end Q484.Curve
