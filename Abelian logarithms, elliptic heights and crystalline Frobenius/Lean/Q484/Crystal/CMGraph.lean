import Q484.Crystal.QuadraticGraph
import Q484.Crystal.CMActionLift
import Q484.Crystal.CMQuadraticRoot
import Q484.Crystal.CMSpread
import Q484.Crystal.CMOpen

namespace Q484.Crystal
open Polynomial Module Filter
universe u

/-- Only fibrewise realizability is required at the CM points. The generic
endomorphism and its equation are specialized by the rational graph argument. -/
theorem scalar_of_quadratic_graph (k : Type u) [Field k] [IsAlgClosed k] [Infinite k]
    [DecidableEq k] {L : Type u} [Field L] [DecidableEq L] [IsAlgClosed L] [Infinite L]
    [Algebra k[X] L] [Algebra (RatFunc k) L] [IsScalarTower k[X] (RatFunc k) L]
   
    {ι R A : Type*} [Infinite ι] [DivisionRing R] [Algebra ℚ R] [Ring A]
    (K : ι → Type*) [∀ t, Field (K t)] [∀ t, Algebra ℚ (K t)]
    (S : ι → Type*) [∀ t, Ring (S t)] [∀ t, Nontrivial (S t)] [∀ t, Algebra ℚ (S t)]
    (i : ∀ t, K t →ₐ[ℚ] S t) (hi : ∀ t, Function.Surjective (i t))
    (hk : ∀ t, finrank ℚ (K t) = 2)
    (hne : ∀ t v, t ≠ v → ¬ Nonempty (K t ≃ₐ[ℚ] K v))
    (j : ι → k) (iso : ∀ t v, j t = j v → Nonempty (S t ≃ₐ[ℚ] S v))
    (O : ι → Type*) [∀ t, Ring (O t)] (r : ∀ t, O t →+* S t)
    (fiber : ∀ t, ∀ (T : WeierstrassCurve k) [T.IsElliptic], T.j = j t →
      ∃ act : O t →+* AddMonoid.End T.toAffine.Point, Function.Injective act ∧
        ∀ (P Q : Bool → MvPolynomial Bool k) (G : AddMonoid.End T.toAffine.Point),
          (∀ᶠ x in cofinite, onGraph T.toAffine P Q x (G x)) → G ∈ Set.range act)
    (W : WeierstrassCurve L) [W.IsElliptic] (hj : W.j = algebraMap k[X] L X)
    (generic : A →+* R) (act : A →+* AddMonoid.End W.toAffine.Point)
    (a : A) (b c : ℤ) (eq : a^2 + (b : A)*a + (c : A) = 0)
    (P Q : Bool → MvPolynomial Bool L)
    (good : ∀ᶠ x in cofinite, onGraph W.toAffine P Q x (act a x)) :
    ∃ q : ℚ, generic a = algebraMap ℚ R q := by
  by_cases h : ∃ q : ℚ, generic a = algebraMap ℚ R q
  · exact h
  push Not at h
  have rel : (generic a)^2 + (b : R)*generic a + (c : R) = 0 := by
    simpa only [map_add,map_mul,map_pow,map_intCast,map_zero] using congrArg generic eq
  have action : ∀ x, act a (act a x) + b • act a x + c • x = 0 := by
    have e := congrArg act eq
    rw [map_add,map_add,map_pow,map_mul,map_intCast,map_intCast,map_zero] at e
    intro x
    rw [← quadratic_apply,e]
    rfl
  obtain ⟨f,hf,hs⟩ := quadratic_graph k W hj P Q (act a) good b c action
  apply scalar_of_cm_spread K S i hi hk hne (generic a) _ (cm_quadratic_degree b c)
    (cm_quadratic_aeval _ b c rel)
  refine spread_outside_finite j (distinct_cm_j j K S i hi hne iso) _ f hf ?_
  intro t ht
  obtain ⟨T,hT,he,U,V,G,hG,hq⟩ := hs (j t) ht
  obtain ⟨ρ,hρ,realize⟩ := fiber t T he
  obtain ⟨y,hy⟩ := cm_graph_lift T.toAffine (r t) ρ hρ realize U V G hG b c hq
  exact ⟨y,cm_quadratic_root (generic a) b c rel h y hy⟩

end Q484.Crystal


