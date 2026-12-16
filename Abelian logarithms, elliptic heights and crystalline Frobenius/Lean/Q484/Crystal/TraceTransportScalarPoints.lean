import Q484.Crystal.TraceTransportFrobComposePoints

namespace Q484.Crystal
open WeierstrassCurve
variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (D₀ : Ideal R) (D₁ : Ideal S)

theorem trace_transport_scalar_power (hD : D₀.map (algebraMap R S) ≤ D₁)
    {U V : Type*} [CommRing U] [CommRing V] [Algebra R U] [Algebra R V]
    [Algebra S V] [IsScalarTower R S V] (q : ℕ) (f : U →ₐ[R] V)
    (x y : U) (z : V) (hx : f x = z)
    (hy : Ideal.Quotient.mk (D₀.map (algebraMap R U)) y =
      Ideal.Quotient.mk (D₀.map (algebraMap R U)) (x^q)) :
    Ideal.Quotient.mk (D₁.map (algebraMap S V)) (f y) =
      Ideal.Quotient.mk (D₁.map (algebraMap S V)) (z^q) := by
  have le : (D₀.map (algebraMap R U)).map f.toRingHom ≤ D₁.map (algebraMap S V) := by
    rw [Ideal.map_map, show f.toRingHom.comp (algebraMap R U) = algebraMap R V from
      RingHom.ext (fun a => f.commutes a), IsScalarTower.algebraMap_eq R S V, ← Ideal.map_map]
    exact Ideal.map_mono hD
  apply Ideal.Quotient.eq.mpr
  rw [← hx, ← map_pow, ← map_sub]
  exact le (Ideal.mem_map_of_mem f.toRingHom (Ideal.Quotient.eq.mp hy))

set_option maxHeartbeats 2400000 in
theorem trace_transport_scalar_points_u (hD : D₀.map (algebraMap R S) ≤ D₁)
    (A W : WeierstrassCurve.Affine R) (A' W' : WeierstrassCurve.Affine S)
    (hW : W' = W.map (algebraMap R S)) (q : ℕ)
    (f : A.CoordinateRing →ₐ[R] A'.CoordinateRing)
    (hf : f (traceFrobX A) = traceFrobX A' ∧ f (traceFrobY A) = traceFrobY A')
    (h : W.CoordinateRing →ₐ[R] W'.CoordinateRing)
    (hh : h (traceFrobX W) = traceFrobX W' ∧ h (traceFrobY W) = traceFrobY W')
    (g : TraceFrobU D₀ A W q → (W.CoordinateRing →ₐ[R] A.CoordinateRing))
    (hg : ∀ i, g i (traceFrobX W) = i.val.1 ∧ g i (traceFrobY W) = i.val.2)
    (G : TraceFrobU D₁ A' W' q → (W'.CoordinateRing →ₐ[S] A'.CoordinateRing))
    (hG : ∀ j, G j (traceFrobX W') = j.val.1 ∧ G j (traceFrobY W') = j.val.2) :
    ∃ k : TraceFrobU D₀ A W q → TraceFrobU D₁ A' W' q,
      ∀ i, f.comp (g i) = ((G (k i)).restrictScalars R).comp h := by
  have he (i : TraceFrobU D₀ A W q) :
      (W'.map (algebraMap S A'.CoordinateRing)).Equation (f i.val.1) (f i.val.2) := by
    have hi := i.property.1
    rw [Affine.equation_iff] at hi ⊢
    rw [hW]
    simpa only [Affine.map, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆,
      map_add, map_mul, map_sub, map_pow, map_zero, AlgHom.commutes,
      ← IsScalarTower.algebraMap_apply R S A'.CoordinateRing] using congrArg f hi
  let k : TraceFrobU D₀ A W q → TraceFrobU D₁ A' W' q := fun i =>
    ⟨(f i.val.1, f i.val.2), he i,
      trace_transport_scalar_power D₀ D₁ hD q f _ _ _ hf.1 i.property.2.1,
      trace_transport_scalar_power D₀ D₁ hD q f _ _ _ hf.2 i.property.2.2⟩
  refine ⟨k, fun i => trace_transport_u_ext W _ _ ?_ ?_⟩
  · change f (g i (traceFrobX W)) = G (k i) (h (traceFrobX W))
    rw [(hg i).1, hh.1, (hG (k i)).1]
  · change f (g i (traceFrobY W)) = G (k i) (h (traceFrobY W))
    rw [(hg i).2, hh.2, (hG (k i)).2]

set_option maxHeartbeats 2400000 in
theorem trace_transport_scalar_points_v (hD : D₀.map (algebraMap R S) ≤ D₁)
    (A W : WeierstrassCurve.Affine R) (A' W' : WeierstrassCurve.Affine S)
    (hW : W' = W.map (algebraMap R S)) (q : ℕ)
    (f : (pdInfinityRing A) →ₐ[R] (pdInfinityRing A'))
    (hf : f (traceFrobT A) = traceFrobT A' ∧ f (traceFrobZ A) = traceFrobZ A')
    (h : (pdInfinityRing W) →ₐ[R] (pdInfinityRing W'))
    (hh : h (traceFrobT W) = traceFrobT W' ∧ h (traceFrobZ W) = traceFrobZ W')
    (g : TraceFrobV D₀ A W q → ((pdInfinityRing W) →ₐ[R] (pdInfinityRing A)))
    (hg : ∀ i, g i (traceFrobT W) = i.val.1 ∧ g i (traceFrobZ W) = i.val.2)
    (G : TraceFrobV D₁ A' W' q → ((pdInfinityRing W') →ₐ[S] (pdInfinityRing A')))
    (hG : ∀ j, G j (traceFrobT W') = j.val.1 ∧ G j (traceFrobZ W') = j.val.2) :
    ∃ k : TraceFrobV D₀ A W q → TraceFrobV D₁ A' W' q,
      ∀ i, f.comp (g i) = ((G (k i)).restrictScalars R).comp h := by
  have he (i : TraceFrobV D₀ A W q) :
      pdInfinityEq (W'.map (algebraMap S (pdInfinityRing A'))) (f i.val.1) (f i.val.2) = 0 := by
    have hi := i.property.1
    change pdInfinityEq (W.map (algebraMap R (pdInfinityRing A))) i.val.1 i.val.2 = 0 at hi
    rw [hW]
    simpa only [pdInfinityEq, Algebra.algebraMap_self_apply, Affine.map, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆,
      map_add, map_mul, map_sub, map_pow, map_zero, AlgHom.commutes,
      ← IsScalarTower.algebraMap_apply R S (pdInfinityRing A')] using congrArg f hi
  let k : TraceFrobV D₀ A W q → TraceFrobV D₁ A' W' q := fun i =>
    ⟨(f i.val.1, f i.val.2), he i,
      trace_transport_scalar_power D₀ D₁ hD q f _ _ _ hf.1 i.property.2.1,
      trace_transport_scalar_power D₀ D₁ hD q f _ _ _ hf.2 i.property.2.2⟩
  refine ⟨k, fun i => trace_infinity_ext W _ _ ?_ ?_⟩
  · change f (g i (traceFrobT W)) = G (k i) (h (traceFrobT W))
    rw [(hg i).1, hh.1, (hG (k i)).1]
  · change f (g i (traceFrobZ W)) = G (k i) (h (traceFrobZ W))
    rw [(hg i).2, hh.2, (hG (k i)).2]

end Q484.Crystal

