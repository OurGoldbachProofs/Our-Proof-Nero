import Q484.Curve.StollFixedOrders

namespace Q484.Curve
open Q484.Geometry
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false

theorem stollFixedFactors {F : Type} [Field F] [CharZero F]
    {L : Type} [NontriviallyNormedField L] [CharZero L] [Algebra F L]
    {G E : Type*} [AddCommGroup G] [AddCommGroup E] [Module L E]
    {g : ℕ} {I : Type} (A : AbelianVariety F) (f : G →+ A.points)
    (log₀ : A.points →+ (Fin g → L)) (trans : (Fin g → L) ≃ₗ[L] E)
    (d e r : I → ℕ) (Jbase : (Fin g → F) ≃ₗ[F] (∀ i, Fin (e i) → Fin (d i) → F))
    (mem : ∀ v : Fin g → F, trans (fun k => algebraMap F L (v k)) ∈
        Submodule.span L (Set.range fun x => trans (log₀ (f x))) ↔
        ∀ i, r i < d i → Jbase v i = 0) :
    (∀ v, v ∈ stollFixed A f.range log₀ ↔ ∀ i, r i < d i → Jbase v i = 0) ∧
    ((∀ i, r i < d i) → stollFixed A f.range log₀ = ⊥) := by
  have span_eq : (Submodule.span L (log₀ '' (f.range : Set A.points))).map
      trans.toLinearMap = Submodule.span L (Set.range fun x => trans (log₀ (f x))) := by
    rw [Submodule.map_span, Set.image_image]
    change Submodule.span L ((fun x => trans (log₀ x)) '' Set.range (fun x => f x)) = _
    rw [← Set.range_comp] <;> rfl
  have test (v : Fin g → F) : v ∈ stollFixed A f.range log₀ ↔
      ∀ i, r i < d i → Jbase v i = 0 := by
    rw [← mem v, ← span_eq]
    constructor
    · exact fun hv => ⟨algebraMap F L ∘ v, hv, rfl⟩
    · rintro ⟨w, hw, he⟩
      have eq : w = algebraMap F L ∘ v := trans.injective he
      subst w
      exact hw
  refine ⟨test, fun low => eq_bot_iff.mpr ?_⟩
  intro v hv
  change v = 0
  apply Jbase.injective
  rw [map_zero]
  exact funext fun i => (test v).mp hv i (low i)

end Q484.Curve



