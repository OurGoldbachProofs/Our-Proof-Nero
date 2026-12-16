import Q484.Crystal.TraceTransportFrobComposePoints
import Q484.Crystal.TraceTransportOverlapTower

namespace Q484.Crystal
variable {R S U : Type*} [CommRing R] [CommRing S] [CommRing U]
    [Algebra R S] [Algebra R U]
set_option maxHeartbeats 3000000

theorem trace_transport_small_detect (W : WeierstrassCurve.Affine R)
    (f g : pdAffineIntersection W →ₐ[R] S) (ε : R)
    (hx : f (pdLocX W (pdAffineIntersection W)) - g (pdLocX W (pdAffineIntersection W)) ∈
      Ideal.span {algebraMap R S ε})
    (hy : f (pdLocY W (pdAffineIntersection W)) - g (pdLocY W (pdAffineIntersection W)) ∈
      Ideal.span {algebraMap R S ε}) :
    ∀ z, f z - g z ∈ Ideal.span {algebraMap R S ε} := by
  let π := Ideal.Quotient.mkₐ R (Ideal.span {algebraMap R S ε})
  have e : π.comp f = π.comp g := by
    apply IsLocalization.algHom_ext (Submonoid.powers (traceFrobY W))
    apply trace_transport_u_ext W
    · exact Ideal.Quotient.eq.mpr hx
    · exact Ideal.Quotient.eq.mpr hy
  intro z
  exact Ideal.Quotient.eq.mp (DFunLike.congr_fun e z)

private theorem small_map (ε : R) (f : U →ₐ[R] S) {x y : U}
    (h : Ideal.Quotient.mk ((Ideal.span {ε}).map (algebraMap R U)) x =
      Ideal.Quotient.mk ((Ideal.span {ε}).map (algebraMap R U)) (y^1)) :
    Ideal.Quotient.mk (Ideal.span {algebraMap R S ε}) (f x) =
      Ideal.Quotient.mk (Ideal.span {algebraMap R S ε}) (f y) := by
  rw [pow_one] at h
  have a := Ideal.mem_map_of_mem f.toRingHom (Ideal.Quotient.eq.mp h)
  rw [Ideal.map_map,show f.toRingHom.comp (algebraMap R U) = algebraMap R S from
    RingHom.ext (fun r => f.commutes r),Ideal.map_span,Set.image_singleton] at a
  apply Ideal.Quotient.eq.mpr
  rw [← map_sub]
  exact a

private theorem small_inverse {B : Type*} [CommRing B] {x y s t X Y S Z : B}
    (h : s = x*t) (k : y*t = 1) (H : S = X*Z) (K : Y*Z = 1)
    (hs : s = S) (ht : t = Z) : x = X ∧ y = Y := by
  rw [ht] at h k
  have eq : x * Z = X * Z := h.symm.trans (hs.trans H)
  have cancel (a b : B) (e : a * Z = b * Z) : a = b := by
    calc
      a = a * Z * Y := by rw [mul_assoc,mul_comm Z Y,K,mul_one]
      _ = b * Z * Y := by rw [e]
      _ = b := by rw [mul_assoc,mul_comm Z Y,K,mul_one]
  exact ⟨cancel _ _ eq,cancel _ _ (k.trans K.symm)⟩

theorem trace_transport_small_diff (A W : WeierstrassCurve.Affine R) (ε : R)
    (fU : TraceFrobU (Ideal.span {ε}) A W 1 → (W.CoordinateRing →ₐ[R] A.CoordinateRing))
    (fV : TraceFrobV (Ideal.span {ε}) A W 1 → (pdInfinityRing W →ₐ[R] pdInfinityRing A))
    (fT : (TraceFrobU (Ideal.span {ε}) A W 1 ⊕ TraceFrobV (Ideal.span {ε}) A W 1) →
      (pdAffineIntersection W →ₐ[R] pdAffineIntersection A))
    (hu : ∀ i, fU i (traceFrobX W) = i.val.1 ∧ fU i (traceFrobY W) = i.val.2)
    (hv : ∀ i, fV i (traceFrobT W) = i.val.1 ∧ fV i (traceFrobZ W) = i.val.2)
    (lf : ∀ i x, fT (.inl i) (algebraMap W.CoordinateRing (pdAffineIntersection W) x) =
      algebraMap A.CoordinateRing (pdAffineIntersection A) (fU i x))
    (rf : ∀ i x, fT (.inr i) (traceTransportOverlapMap W x) =
      traceTransportOverlapMap A (fV i x)) :
    (∀ i j x, fU j x - fU i x ∈ Ideal.span {algebraMap R A.CoordinateRing ε}) ∧
    (∀ i j x, fV j x - fV i x ∈ Ideal.span {algebraMap R (pdInfinityRing A) ε}) ∧
    (∀ i j x, fT j x - fT i x ∈ Ideal.span {algebraMap R (pdAffineIntersection A) ε}) := by
  refine ⟨?_,?_,?_⟩
  · intro i j x
    let π := Ideal.Quotient.mkₐ R ((Ideal.span {ε}).map (algebraMap R A.CoordinateRing))
    have e : π.comp (fU j) = π.comp (fU i) := by
      apply trace_transport_u_ext W
      · change π (fU j (traceFrobX W)) = π (fU i (traceFrobX W))
        rw [(hu j).1,(hu i).1]
        exact j.property.2.1.trans i.property.2.1.symm
      · change π (fU j (traceFrobY W)) = π (fU i (traceFrobY W))
        rw [(hu j).2,(hu i).2]
        exact j.property.2.2.trans i.property.2.2.symm
    have a := Ideal.Quotient.eq.mp (show Ideal.Quotient.mk
      ((Ideal.span {ε}).map (algebraMap R A.CoordinateRing)) (fU j x) = Ideal.Quotient.mk ((Ideal.span {ε}).map (algebraMap R A.CoordinateRing)) (fU i x) from
      DFunLike.congr_fun e x)
    simpa only [Ideal.map_span,Set.image_singleton] using a
  · intro i j x
    let π := Ideal.Quotient.mkₐ R ((Ideal.span {ε}).map (algebraMap R (pdInfinityRing A)))
    have e : π.comp (fV j) = π.comp (fV i) := by
      apply trace_infinity_ext W
      · change π (fV j (traceFrobT W)) = π (fV i (traceFrobT W))
        rw [(hv j).1,(hv i).1]
        exact j.property.2.1.trans i.property.2.1.symm
      · change π (fV j (traceFrobZ W)) = π (fV i (traceFrobZ W))
        rw [(hv j).2,(hv i).2]
        exact j.property.2.2.trans i.property.2.2.symm
    have a := Ideal.Quotient.eq.mp (show Ideal.Quotient.mk
      ((Ideal.span {ε}).map (algebraMap R (pdInfinityRing A))) (fV j x) = Ideal.Quotient.mk ((Ideal.span {ε}).map (algebraMap R (pdInfinityRing A))) (fV i x) from
      DFunLike.congr_fun e x)
    simpa only [Ideal.map_span,Set.image_singleton] using a
  · let π := Ideal.Quotient.mk (Ideal.span {algebraMap R (pdAffineIntersection A) ε})
    have aux (i : TraceFrobU (Ideal.span {ε}) A W 1 ⊕ TraceFrobV (Ideal.span {ε}) A W 1) :
        π (fT i (pdLocX W (pdAffineIntersection W))) = π (pdLocX A (pdAffineIntersection A)) ∧
        π (fT i (pdLocY W (pdAffineIntersection W))) = π (pdLocY A (pdAffineIntersection A)) := by
      cases i with
      | inl i =>
        let l := IsScalarTower.toAlgHom R A.CoordinateRing (pdAffineIntersection A)
        change π (fT (.inl i) (algebraMap _ _ (traceFrobX W))) = π (l (traceFrobX A)) ∧
          π (fT (.inl i) (algebraMap _ _ (traceFrobY W))) = π (l (traceFrobY A))
        rw [lf,lf,(hu i).1,(hu i).2]
        exact ⟨small_map ε l i.property.2.1,small_map ε l i.property.2.2⟩
      | inr i =>
        letI := traceTransportOverlapAlgebra W
        letI := traceTransportOverlapAlgebra A
        have hs := congrArg (fT (.inr i)) (trace_transport_overlap_coordinates W).1
        have ht := congrArg (fT (.inr i)) (trace_transport_overlap_coordinates W).2
        rw [map_mul] at hs
        rw [map_mul,map_one] at ht
        have h := congrArg π hs
        have k := congrArg π ht
        have H := congrArg π (trace_transport_overlap_coordinates A).1
        have K := congrArg π (trace_transport_overlap_coordinates A).2
        rw [map_mul] at h H
        rw [map_mul,map_one] at k K
        refine small_inverse h k H K ?_ ?_
        · change π (fT (.inr i) (traceTransportOverlapMap W (traceFrobT W))) =
            π (traceTransportOverlapMap A (traceFrobT A))
          rw [rf,(hv i).1]
          exact small_map ε (traceTransportOverlapMap A) i.property.2.1
        · change π (fT (.inr i) (traceTransportOverlapMap W (traceFrobZ W))) =
            π (traceTransportOverlapMap A (traceFrobZ A))
          rw [rf,(hv i).2]
          exact small_map ε (traceTransportOverlapMap A) i.property.2.2
    intro i j
    exact trace_transport_small_detect W (fT j) (fT i) ε
      (Ideal.Quotient.eq.mp ((aux j).1.trans (aux i).1.symm))
      (Ideal.Quotient.eq.mp ((aux j).2.trans (aux i).2.symm))

end Q484.Crystal

