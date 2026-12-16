import Q484.Crystal.FiniteModel
import Q484.Crystal.Submodel

namespace Q484.Crystal
open Polynomial

/-- The points, the coordinates of their images, and nonvanishing values
of denominators may be included among the finite list. -/
theorem spread_open_model (k : Type*) [Field k] [IsAlgClosed k]
    {L ι τ : Type*} [Field L] [Algebra k[X] L] [Algebra (RatFunc k) L]
    [IsScalarTower k[X] (RatFunc k) L] [Algebra.IsAlgebraic (RatFunc k) L]
    [Fintype ι] [Fintype τ] (x : ι → L) (d : τ → L) (hd : ∀ t, d t ≠ 0) :
    ∃ B : Subalgebra k[X] L, ∃ g : B →ₐ[k[X]] L, Function.Injective g ∧
      ∃ c : ι → B, (∀ i, g (c i) = x i) ∧
      ∃ e : τ → B, (∀ t, g (e t) = d t) ∧ (∀ t, IsUnit (e t)) ∧
      ∃ f : k[X], f ≠ 0 ∧ ∀ j : k, f.eval j ≠ 0 →
        ∃ y : B →+* k, (∀ p : k[X], y (algebraMap k[X] B p) = p.eval j) ∧
          ∀ t, y (e t) ≠ 0 := by
  let z : ι ⊕ (τ ⊕ τ) → L := Sum.elim x (Sum.elim d (fun t => (d t)⁻¹))
  obtain ⟨B,g,hg,b,hb,gen⟩ := coefficient_submodel k z
  let e := fun t : τ => b (.inr (.inl t))
  have unit (t : τ) : IsUnit (e t) := by
    suffices eq : e t * b (.inr (.inr t)) = 1 from
      ⟨⟨e t,b (.inr (.inr t)),eq,(mul_comm _ _).trans eq⟩,rfl⟩
    apply hg
    rw [map_mul,map_one]
    change g (b (.inr (.inl t))) * g (b (.inr (.inr t))) = 1
    rw [hb,hb]
    exact mul_inv_cancel₀ (hd t)
  refine ⟨B,g,hg,fun i => b (.inl i),fun i => hb (.inl i),e,
    fun t => hb (.inr (.inl t)),unit,?_⟩
  obtain ⟨f,hf,hs⟩ := finite_model_points k g b gen
  refine ⟨f,hf,fun j hj => ?_⟩
  obtain ⟨y,hy⟩ := hs j hj
  exact ⟨y,hy,fun t => ((unit t).map y).ne_zero⟩

end Q484.Crystal

