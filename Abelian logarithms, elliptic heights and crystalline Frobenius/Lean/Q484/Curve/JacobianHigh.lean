import Q484.Curve.TraceCharts
import Q484.Curve.HighFactors

namespace Q484.Curve
open CategoryTheory Q484.Geometry Module
open scoped CategoryTheory.MonObj
noncomputable section

variable {k : Type} [Field k]

def factorDifferential (J B : AbelianVariety k) (f : B.variety ⟶ J.variety)
    [IsMonHom f] : lieSpace B.variety B.origin →ₗ[k] lieSpace J.variety J.origin :=
  TraceTangent.tangentProjection J.variety B.variety J.origin B.origin f
    (MonObj.one_comp (X := fieldSource k) f)

/-- The image of the differential of the high subproduct under an isogeny
is the coordinate subspace supported on the high factors. -/
theorem highSubproductLie {I : Type} (d r : I → ℕ)
    (J B : AbelianVariety k) (f : B.variety ⟶ J.variety) [IsMonHom f]
    (e : lieSpace J.variety J.origin ≃ₗ[k] (∀ i, Fin (d i) → k))
    (b : lieSpace B.variety B.origin ≃ₗ[k] (∀ i : {i // d i ≤ r i}, Fin (d i.val) → k))
    (high : ∀ x (i : {i // d i ≤ r i}), e (factorDifferential J B f x) i.val = b x i)
    (low : ∀ x i, r i < d i → e (factorDifferential J B f x) i = 0) :
    (LinearMap.range (factorDifferential J B f)).map e.toLinearMap =
      factorSpace k (fun i => Fin (d i)) {i | d i ≤ r i} := by
  ext v
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩ i hi
    exact low x i (lt_of_not_ge hi)
  · intro hv
    obtain ⟨x, hx⟩ := b.surjective (fun i => v i.val)
    refine ⟨_, ⟨x, rfl⟩, ?_⟩
    funext i
    by_cases hi : d i ≤ r i
    · exact (high x ⟨i, hi⟩).trans (congrFun hx ⟨i, hi⟩)
    · exact (low x i (lt_of_not_ge hi)).trans (hv i hi).symm

theorem jacobianHighFactors [CharZero k] {I : Type} (d r : I → ℕ)
    (J B : AbelianVariety k) (f : B.variety ⟶ J.variety) [IsMonHom f]
    (e : lieSpace J.variety J.origin ≃ₗ[k] (∀ i, Fin (d i) → k))
    (b : lieSpace B.variety B.origin ≃ₗ[k] (∀ i : {i // d i ≤ r i}, Fin (d i.val) → k))
    (high : ∀ x (i : {i // d i ≤ r i}), e (factorDifferential J B f x) i.val = b x i)
    (low : ∀ x i, r i < d i → e (factorDifferential J B f x) i = 0)
    {L : Type} [Field L] [Algebra k L]
    (fixed : ∀ z : k, (∀ σ : k ≃ₐ[ℚ] k, σ z = z) → ∃ q : ℚ, algebraMap ℚ k q = z)
    (V : Submodule k (lieSpace J.variety J.origin))
    (W : ∀ i, Submodule L (Fin (d i) → L))
    (compare : ∀ v, v ∈ V ↔ ∀ i, algebraMap k L ∘ e v i ∈ W i)
    (stable : ∀ i (σ : k ≃ₐ[ℚ] k) (v : Fin (d i) → k),
      algebraMap k L ∘ v ∈ W i → algebraMap k L ∘ (σ ∘ v) ∈ W i)
    (rank : ∀ i, finrank L (W i) = min (r i) (d i))
    (project : ∀ i (v : Fin (d i) → k), v ≠ 0 →
      (∃ q : Fin (d i) → ℚ, v = algebraMap ℚ k ∘ q) →
      finrank L ((W i).map (Submodule.span L {algebraMap k L ∘ v}).mkQ) =
        min (r i) (d i - 1)) :
    V = LinearMap.range (factorDifferential J B f) := by
  let U (i : I) : Submodule k (Fin (d i) → k) :=
    (W i).restrictScalars k |>.comap
      ({ toFun := fun v => algebraMap k L ∘ v
         map_add' := by intro x y; ext j; simp
         map_smul' := by intro a x; ext j; simp [Algebra.smul_def] } :
        (Fin (d i) → k) →ₗ[k] (Fin (d i) → L))
  have hz (i : I) (hi : r i < d i) : U i = ⊥ := by
    apply low_factor_zero fixed (U i) (W i) (r i) (stable i) (fun _ => Iff.rfl)
    · simpa only [Fintype.card_fin] using rank i
    · simpa only [Fintype.card_fin] using project i
    · simpa only [Fintype.card_fin] using hi
  have hr := highSubproductLie d r J B f e b high low
  ext v
  have hm : e v ∈ (LinearMap.range (factorDifferential J B f)).map e.toLinearMap ↔
      v ∈ LinearMap.range (factorDifferential J B f) := by
    constructor
    · rintro ⟨x, hx, h⟩
      exact e.injective h ▸ hx
    · exact fun h => ⟨v, h, rfl⟩
  rw [← hm, hr, compare]
  constructor
  · intro h i hi
    have hv : e v i ∈ U i := h i
    rw [hz i (lt_of_not_ge hi)] at hv
    exact hv
  · intro h i
    by_cases hi : d i ≤ r i
    · have full : W i = ⊤ := by
        apply Submodule.eq_of_le_of_finrank_eq le_top
        rw [rank, min_eq_right hi, finrank_top, Module.finrank_pi, Fintype.card_fin]
      rw [full]
      exact Submodule.mem_top
    · change e v i ∈ U i
      rw [h i hi]
      exact (U i).zero_mem

end
end Q484.Curve
