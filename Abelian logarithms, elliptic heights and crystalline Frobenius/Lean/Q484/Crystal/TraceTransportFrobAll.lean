import Q484.Crystal.TraceTransportCurveLevel
import Q484.Crystal.TraceTransportFrobFamilies

namespace Q484.Crystal
universe u
variable {R : Type u} [CommRing R] {D₀ : Ideal R}

private theorem trace_frob_map_coeff {B : Type u} [CommRing B] [Algebra R B]
    (q : ℕ) {x y : R} (he : x-y^q ∈ D₀) :
    algebraMap R B x - algebraMap R B y ^ q ∈ D₀.map (algebraMap R B) := by
  rw [← map_pow, ← map_sub]
  exact Ideal.mem_map_of_mem _ he

set_option maxHeartbeats 7000000 in
theorem trace_transport_frob_all (A W : WeierstrassCurve.Affine R) [A.IsElliptic] [W.IsElliptic]
    (g : DividedPowers D₀) (m : R) (hm : D₀ = Ideal.span {m})
    {p n : ℕ} (hp : p.Prime) (hn : (p : R)^n = 0) (r : ℕ)
    [CharP (A.CoordinateRing ⧸ D₀.map (algebraMap R A.CoordinateRing)) p]
    [CharP (pdInfinityRing A ⧸ D₀.map (algebraMap R (pdInfinityRing A))) p]
    (h₁ : W.a₁-A.a₁^(p^r) ∈ D₀) (h₂ : W.a₂-A.a₂^(p^r) ∈ D₀)
    (h₃ : W.a₃-A.a₃^(p^r) ∈ D₀) (h₄ : W.a₄-A.a₄^(p^r) ∈ D₀)
    (h₆ : W.a₆-A.a₆^(p^r) ∈ D₀) :
    letI := traceTransportOverlapAlgebra A
    letI := trace_transport_overlap_tower A
    letI := traceTransportOverlapAlgebra W
    letI := trace_transport_overlap_tower W
    let L := TraceFrobAffine (D₀.map (algebraMap R A.CoordinateRing))
      (W.map (algebraMap R A.CoordinateRing)) (p^r) (traceFrobX A) (traceFrobY A)
    let M := TraceFrobInfinity (D₀.map (algebraMap R (pdInfinityRing A)))
      (W.map (algebraMap R (pdInfinityRing A))) (p^r) (traceFrobT A) (traceFrobZ A)
    Nonempty L ∧ Nonempty M ∧
    ∃ P : PrimitiveCover R W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W)
        A.CoordinateRing (pdInfinityRing A) (pdAffineIntersection A) L M (L ⊕ M),
      (∀ i, P.left.f i (traceFrobX W) = i.val.1 ∧ P.left.f i (traceFrobY W) = i.val.2) ∧
      (∀ i, P.right.f i (traceFrobT W) = i.val.1 ∧ P.right.f i (traceFrobZ W) = i.val.2) ∧
      (∀ i j k s, P.homologyMap i j = P.homologyMap k s) ∧
      P.realized g (p^n) := by
  intro L M
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨h,_⟩ := principalPD_exists g m hm (algebraMap R A.CoordinateRing) rfl
  obtain ⟨k,_⟩ := principalPD_exists g m hm (algebraMap R (pdInfinityRing A)) rfl
  have nilU := (trace_transport_pd_level A.CoordinateRing hp hn h).2
  have nilV := (trace_transport_pd_level (pdInfinityRing A) hp hn k).2
  have coeff (B : Type u) [CommRing B] [Algebra R B]
      [CharP (B ⧸ D₀.map (algebraMap R B)) p] :
      (W.map (algebraMap R B)).map (Ideal.Quotient.mk (D₀.map (algebraMap R B))) =
      (A.map (algebraMap R B)).map ((iterateFrobenius (B ⧸ D₀.map (algebraMap R B)) p r).comp
        (Ideal.Quotient.mk (D₀.map (algebraMap R B)))) :=
    trace_transport_frob_coeffs _ _ _ p r (trace_frob_map_coeff (B := B) _ h₁)
      (trace_frob_map_coeff (B := B) _ h₂) (trace_frob_map_coeff (B := B) _ h₃)
      (trace_frob_map_coeff (B := B) _ h₄) (trace_frob_map_coeff (B := B) _ h₆)
  obtain ⟨ne,_,_,bu,_⟩ := trace_transport_frob_affine _ nilU (A.map (algebraMap R A.CoordinateRing))
    (W.map (algebraMap R A.CoordinateRing)) p r (coeff A.CoordinateRing) _ _
    (trace_transport_frob_basis_affine A)
  obtain ⟨me,_,_,bv,_⟩ := trace_transport_frob_infinity_base _ nilV
    (A.map (algebraMap R (pdInfinityRing A))) W p r (coeff (pdInfinityRing A)) _ _
    (trace_transport_frob_basis_infinity A)
  exact ⟨ne,me,trace_transport_curve_level A W g m hm hp hn (p^r)
    (fun i : L => i.val.1) (fun i => i.val.2) (fun i : M => i.val.1) (fun i => i.val.2)
    bu bv (fun i => i.property.2) (fun i => i.property.2)⟩

end Q484.Crystal
