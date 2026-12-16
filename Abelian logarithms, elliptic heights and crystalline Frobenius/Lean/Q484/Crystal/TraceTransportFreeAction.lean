import Q484.Crystal.TraceTransportFreeLevel
import Q484.Crystal.TraceTransportFrobSpec
import Q484.Crystal.TraceTransportCurveFree
import Q484.Crystal.TraceTransportFrobFamilies

namespace Q484.Crystal
universe u
variable {R : Type u} [CommRing R] {D₀ : Ideal R}

private theorem trace_free_map_coeff {B : Type u} [CommRing B] [Algebra R B]
    (q : ℕ) {x y : R} (he : x-y^q ∈ D₀) :
    algebraMap R B x - algebraMap R B y ^ q ∈ D₀.map (algebraMap R B) := by
  rw [← map_pow, ← map_sub]
  exact Ideal.mem_map_of_mem _ he

set_option maxHeartbeats 7000000 in
theorem trace_transport_free_action_exists (A W : WeierstrassCurve.Affine R) [A.IsElliptic] [W.IsElliptic]
    (g : DividedPowers D₀) (lift : ∀ (B : Type u) [CommRing B] [Algebra R B] [Module.Free R B],
      ∃ h : DividedPowers (D₀.map (algebraMap R B)), g.IsDPMorphism h (algebraMap R B))
    {p n : ℕ} (hp : p.Prime) (hn : (p : R)^n = 0) (r : ℕ)
    [CharP (A.CoordinateRing ⧸ D₀.map (algebraMap R A.CoordinateRing)) p]
    [CharP (pdInfinityRing A ⧸ D₀.map (algebraMap R (pdInfinityRing A))) p]
    (h₁ : W.a₁-A.a₁^(p^r) ∈ D₀) (h₂ : W.a₂-A.a₂^(p^r) ∈ D₀)
    (h₃ : W.a₃-A.a₃^(p^r) ∈ D₀) (h₄ : W.a₄-A.a₄^(p^r) ∈ D₀)
    (h₆ : W.a₆-A.a₆^(p^r) ∈ D₀) :
    Nonempty (TraceFrobAction g (p^n) A W (p^r)) := by
  let L := TraceFrobU D₀ A W (p^r)
  let M := TraceFrobV D₀ A W (p^r)
  letI := trace_transport_curve_free_u A
  letI := trace_transport_curve_free_v A
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨h,_⟩ := lift A.CoordinateRing
  obtain ⟨k,_⟩ := lift (pdInfinityRing A)
  have nilU := (trace_transport_pd_level A.CoordinateRing hp hn h).2
  have nilV := (trace_transport_pd_level (pdInfinityRing A) hp hn k).2
  have coeff (B : Type u) [CommRing B] [Algebra R B]
      [CharP (B ⧸ D₀.map (algebraMap R B)) p] :
      (W.map (algebraMap R B)).map (Ideal.Quotient.mk (D₀.map (algebraMap R B))) =
      (A.map (algebraMap R B)).map ((iterateFrobenius (B ⧸ D₀.map (algebraMap R B)) p r).comp
        (Ideal.Quotient.mk (D₀.map (algebraMap R B)))) :=
    trace_transport_frob_coeffs _ _ _ p r (trace_free_map_coeff (B := B) _ h₁)
      (trace_free_map_coeff (B := B) _ h₂) (trace_free_map_coeff (B := B) _ h₃)
      (trace_free_map_coeff (B := B) _ h₄) (trace_free_map_coeff (B := B) _ h₆)
  obtain ⟨ne,_,_,bu,_⟩ := trace_transport_frob_affine _ nilU (A.map (algebraMap R A.CoordinateRing))
    (W.map (algebraMap R A.CoordinateRing)) p r (coeff A.CoordinateRing) _ _
    (trace_transport_frob_basis_affine A)
  obtain ⟨me,_,_,bv,_⟩ := trace_transport_frob_infinity_base _ nilV
    (A.map (algebraMap R (pdInfinityRing A))) W p r (coeff (pdInfinityRing A)) _ _
    (trace_transport_frob_basis_infinity A)
  obtain ⟨i⟩ := ne
  obtain ⟨j⟩ := me
  obtain ⟨P,l,v,_,real⟩ := trace_transport_curve_free_level A W g lift hp hn (p^r)
    (fun i : L => i.val.1) (fun i => i.val.2) (fun i : M => i.val.1) (fun i => i.val.2)
    bu bv (fun i => i.property.2) (fun i => i.property.2)
  exact ⟨⟨P,l,v,real,i,j⟩⟩

end Q484.Crystal

