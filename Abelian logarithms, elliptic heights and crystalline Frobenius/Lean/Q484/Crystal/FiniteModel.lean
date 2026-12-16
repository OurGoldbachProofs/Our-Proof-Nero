import Q484.Crystal.ArbitrarySpread

namespace Q484.Crystal
open Polynomial

private theorem factor_through_presentation {P B k : Type*}
    [CommRing P] [CommRing B] [Field k] (q : P →+* B)
    (hq : Function.Surjective q) (e : P →+* k)
    (he : ∀ a, q a = 0 → e a = 0) :
    ∃ y : B →+* k, ∀ x, y (q x) = e x := by
  choose s hs using hq
  have h (a : P) : e (s (q a)) = e a := by
    rw [← sub_eq_zero, ← map_sub]
    apply he
    rw [map_sub,hs,sub_self]
  let y : B →+* k := {
    toFun := fun b => e (s b)
    map_zero' := by simpa using h 0
    map_one' := by simpa using h 1
    map_add' := fun a b => by simpa only [map_add,hs] using h (s a + s b)
    map_mul' := fun a b => by simpa only [map_mul,hs] using h (s a * s b) }
  exact ⟨y,h⟩

/-- The model itself can have nonintegral generators over the parameter
ring. A finite set of generators suffices, with no bound on relations. -/
theorem finite_model_points (k : Type*) [Field k] [IsAlgClosed k]
    {L ι B : Type*} [Field L] [Algebra k[X] L] [Algebra (RatFunc k) L]
    [IsScalarTower k[X] (RatFunc k) L]
    [Fintype ι] [CommRing B] [Algebra k[X] B]
    (g : B →ₐ[k[X]] L) (c : ι → B)
    (hc : Function.Surjective (MvPolynomial.eval₂Hom (algebraMap k[X] B) c)) :
    ∃ f : k[X], f ≠ 0 ∧ ∀ j : k, f.eval j ≠ 0 →
      ∃ y : B →+* k, ∀ p : k[X], y (algebraMap k[X] B p) = p.eval j := by
  let q := MvPolynomial.eval₂Hom (algebraMap k[X] B) c
  have hg : g.toRingHom.comp q = MvPolynomial.eval₂Hom (algebraMap k[X] L) (g ∘ c) := by
    apply MvPolynomial.ringHom_ext <;> intro a <;> simp [q]
  obtain ⟨f,hf,hs⟩ := spread_arbitrary k (g ∘ c)
  refine ⟨f,hf,?_⟩
  intro j hj
  obtain ⟨z,hz⟩ := hs j hj
  obtain ⟨y,hy⟩ := factor_through_presentation q hc
    (MvPolynomial.eval₂Hom (Polynomial.evalRingHom j) z) (fun p hp => hz p (by
      rw [← hg,RingHom.comp_apply,hp,map_zero]))
  refine ⟨y,fun p => ?_⟩
  simpa [q] using hy (MvPolynomial.C p)

end Q484.Crystal

