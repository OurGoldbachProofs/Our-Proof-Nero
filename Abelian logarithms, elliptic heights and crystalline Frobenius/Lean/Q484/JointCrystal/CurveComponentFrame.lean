import Q484.JointCrystal.CurveComponentDescent
import Q484.JointCrystal.CurveMixedLocalTorusFields

open NumberField
namespace Q484.JointCrystal
open Q484.Division Q484.Mixed

variable {K L : Type} [Field K] [NumberField K] [Field L] [Algebra K L] [IsGalois K L]
  {G Y B : Type} [AddCommGroup G] [DistribMulAction (L ≃ₐ[K] L) G]
  [AddCommGroup Y] [MulAction (L ≃ₐ[K] L) Y]

theorem curve_component_frame
    (M : IntermediateField K L) [NumberField M] [Normal K M] (w : Ideal (𝓞 M))
    (N : ℕ) (Q : G) (sub : M.fixingSubgroup ≤ divStabilizer K L N Q)
    (c : G → Y) (hc : ∀ (g : L ≃ₐ[K] L) x, c (g • x) = g • c x)
    (π : Y → B) (inc : Additive Lˣ →+ Y) (read : Y → L)
    (eqv : ∀ (g : L ≃ₐ[K] L) y, π (g • y) = π y → read (g • y) = g (read y))
    (unit : ∀ x, N • x = N • Q →
      ∃ z : M, algebraMap M L z = read (c x) ^ N ∧ localPowerUnit w z)
    (trans : ∀ x, N • x = N • Q → ∀ t : Additive Lˣ, N • t = 0 →
      read (c x + inc t) = read (c x) * (t.toMul : L)) :
    ∃ f : Y → M, ∀ y, (∃ x, N • x = N • Q ∧ c x = y) →
      localPowerUnit w (f y ^ N) ∧
      (∀ σ : M ≃ₐ[K] M, π (σ.liftNormal L • y) = π y → f (σ.liftNormal L • y) = σ (f y)) ∧
      (∀ t : Additive Lˣ, N • t = 0 →
        algebraMap M L (f (y + inc t)) = algebraMap M L (f y) * (t.toMul : L)) := by
  obtain ⟨f,hf,h⟩ := curve_component_descent M N Q sub c hc π read eqv
  refine ⟨f,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨val,action⟩ := h x hx
  refine ⟨?_,action,?_⟩
  · obtain ⟨z,hz,hu⟩ := unit x hx
    have e : f (c x) ^ N = z := by
      apply (algebraMap M L).injective
      rw [map_pow,val,hz]
    exact e.symm ▸ hu
  · intro t ht
    have hp : (t.toMul : L) ^ N = 1 := by
      have he : t.toMul ^ N = 1 := congrArg Additive.toMul ht
      exact congrArg (fun u : Lˣ => (u : L)) he
    have hm : (t.toMul : L) ∈ M := by
      rw [← InfiniteGalois.fixedField_fixingSubgroup M, IntermediateField.mem_fixedField_iff]
      exact fun g hg => (mem_divStabilizer.mp (sub hg)).2.2 _ hp
    rw [val]
    refine (hf _ ?_).trans (trans x hx t ht)
    rw [trans x hx t ht,← val]
    exact M.mul_mem (f (c x)).property hm

end Q484.JointCrystal
