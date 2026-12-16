import Q484.Crystal.TraceTransportFrobBasis
import Q484.Crystal.TraceTransportFrobFamilies
import Q484.Crystal.TraceTransportInfinityAtlas
import Q484.Crystal.TraceTransportULift

namespace Q484.Crystal
open WeierstrassCurve
noncomputable section
variable {R : Type*} [CommRing R] (D₀ : Ideal R)

theorem trace_transport_frob_compose_power {U V : Type*} [CommRing U] [CommRing V]
    [Algebra R U] [Algebra R V] (q r s : ℕ) (f : V →ₐ[R] U)
    (x : U) (y z : V)
    (h : Ideal.Quotient.mk (D₀.map (algebraMap R U)) (f y) =
      Ideal.Quotient.mk (D₀.map (algebraMap R U)) (x^(q^r)))
    (k : Ideal.Quotient.mk (D₀.map (algebraMap R V)) z =
      Ideal.Quotient.mk (D₀.map (algebraMap R V)) (y^(q^s))) :
    Ideal.Quotient.mk (D₀.map (algebraMap R U)) (f z) =
      Ideal.Quotient.mk (D₀.map (algebraMap R U)) (x^(q^(r+s))) := by
  have he : (D₀.map (algebraMap R V)).map f.toRingHom = D₀.map (algebraMap R U) := by
    rw [Ideal.map_map, show f.toRingHom.comp (algebraMap R V) = algebraMap R U from
      RingHom.ext (fun a => f.commutes a)]
  have hm := Ideal.mem_map_of_mem f.toRingHom (Ideal.Quotient.eq.mp k)
  rw [he] at hm
  refine Eq.trans (b := Ideal.Quotient.mk (D₀.map (algebraMap R U)) (f (y^(q^s)))) ?_ ?_
  · apply Ideal.Quotient.eq.mpr
    rw [← map_sub]
    exact hm
  · rw [pow_add, pow_mul, map_pow f, map_pow _ (f y), h, map_pow _ (x^(q^r))]

variable (A B W : WeierstrassCurve.Affine R)

abbrev TraceFrobU (A W : WeierstrassCurve.Affine R) (q : ℕ) :=
  TraceFrobAffine (D₀.map (algebraMap R A.CoordinateRing))
    (W.map (algebraMap R A.CoordinateRing)) q (traceFrobX A) (traceFrobY A)

set_option maxHeartbeats 1600000 in
theorem trace_transport_frob_compose_u (q r s : ℕ)
    (f : B.CoordinateRing →ₐ[R] A.CoordinateRing) (g : W.CoordinateRing →ₐ[R] B.CoordinateRing)
    (i : TraceFrobU D₀ A B (q^r)) (j : TraceFrobU D₀ B W (q^s))
    (hi : f (traceFrobX B) = i.val.1 ∧ f (traceFrobY B) = i.val.2)
    (hj : g (traceFrobX W) = j.val.1 ∧ g (traceFrobY W) = j.val.2)
    (F : TraceFrobU D₀ A W (q^(r+s)) → (W.CoordinateRing →ₐ[R] A.CoordinateRing))
    (hF : ∀ k, F k (traceFrobX W) = k.val.1 ∧ F k (traceFrobY W) = k.val.2) :
    ∃ k, f.comp g = F k := by
  have he : (W.map (algebraMap R A.CoordinateRing)).Equation (f j.val.1) (f j.val.2) := by
    have h := j.property.1
    rw [Affine.equation_iff] at h ⊢
    simpa only [Affine.map, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆,
      map_add, map_mul, map_sub, map_pow, map_zero, AlgHom.commutes] using congrArg f h
  let k : TraceFrobU D₀ A W (q^(r+s)) :=
    ⟨(f j.val.1, f j.val.2), he,
      trace_transport_frob_compose_power D₀ q r s f (traceFrobX A) (traceFrobX B) j.val.1
        (by rw [hi.1]; exact i.property.2.1) j.property.2.1,
      trace_transport_frob_compose_power D₀ q r s f (traceFrobY A) (traceFrobY B) j.val.2
        (by rw [hi.2]; exact i.property.2.2) j.property.2.2⟩
  exact ⟨k, trace_transport_u_ext W _ _ ((congrArg f hj.1).trans (hF k).1.symm)
    ((congrArg f hj.2).trans (hF k).2.symm)⟩

abbrev TraceFrobV (A W : WeierstrassCurve.Affine R) (q : ℕ) :=
  TraceFrobInfinity (D₀.map (algebraMap R (pdInfinityRing A)))
    (W.map (algebraMap R (pdInfinityRing A))) q (traceFrobT A) (traceFrobZ A)

set_option maxHeartbeats 1600000 in
theorem trace_transport_frob_compose_v (q r s : ℕ)
    (f : (pdInfinityRing B) →ₐ[R] (pdInfinityRing A)) (g : (pdInfinityRing W) →ₐ[R] (pdInfinityRing B))
    (i : TraceFrobV D₀ A B (q^r)) (j : TraceFrobV D₀ B W (q^s))
    (hi : f (traceFrobT B) = i.val.1 ∧ f (traceFrobZ B) = i.val.2)
    (hj : g (traceFrobT W) = j.val.1 ∧ g (traceFrobZ W) = j.val.2)
    (F : TraceFrobV D₀ A W (q^(r+s)) → ((pdInfinityRing W) →ₐ[R] (pdInfinityRing A)))
    (hF : ∀ k, F k (traceFrobT W) = k.val.1 ∧ F k (traceFrobZ W) = k.val.2) :
    ∃ k, f.comp g = F k := by
  have he : pdInfinityEq (W.map (algebraMap R (pdInfinityRing A))) (f j.val.1) (f j.val.2) = 0 := by
    have h := j.property.1
    change pdInfinityEq (W.map (algebraMap R (pdInfinityRing B))) j.val.1 j.val.2 = 0 at h
    simpa only [pdInfinityEq, Algebra.algebraMap_self_apply, Affine.map, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆,
      map_add, map_mul, map_sub, map_pow, map_zero, AlgHom.commutes] using congrArg f h
  let k : TraceFrobV D₀ A W (q^(r+s)) :=
    ⟨(f j.val.1, f j.val.2), he,
      trace_transport_frob_compose_power D₀ q r s f (traceFrobT A) (traceFrobT B) j.val.1
        (by rw [hi.1]; exact i.property.2.1) j.property.2.1,
      trace_transport_frob_compose_power D₀ q r s f (traceFrobZ A) (traceFrobZ B) j.val.2
        (by rw [hi.2]; exact i.property.2.2) j.property.2.2⟩
  exact ⟨k, trace_infinity_ext W _ _ ((congrArg f hj.1).trans (hF k).1.symm)
    ((congrArg f hj.2).trans (hF k).2.symm)⟩

end
end Q484.Crystal

