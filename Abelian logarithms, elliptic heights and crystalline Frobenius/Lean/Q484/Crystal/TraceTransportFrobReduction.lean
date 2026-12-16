import Q484.Crystal.PDInfinityCoordinate

namespace Q484.Crystal
open Polynomial WeierstrassCurve.Affine
variable {R : Type*} [CommRing R]

theorem trace_frob_nonunit [Nontrivial R] {p n : ℕ} (hn : (p:R)^n = 0) :
    ¬ IsUnit (p:R) :=
  IsNilpotent.not_isUnit ⟨n,hn⟩

theorem trace_frob_reduction_of_add (U : Type*) [CommRing U] [Algebra R U]
    (p : ℕ) (hp : p.Prime) (hn : ¬ IsUnit (p:R)) (π : U →+ R) (hπ : π 1 = 1) :
    Nontrivial (U ⧸ (Ideal.span {(p:R)}).map (algebraMap R U)) ∧
    CharP (U ⧸ (Ideal.span {(p:R)}).map (algebraMap R U)) p := by
  rw [Ideal.map_span,Set.image_singleton,map_natCast]
  have nt : Nontrivial (U ⧸ Ideal.span {(p:U)}) := by
    apply Ideal.Quotient.nontrivial_iff.mpr
    rw [ne_eq,Ideal.span_singleton_eq_top]
    intro hu
    obtain ⟨z,hz⟩ := isUnit_iff_exists_inv.mp hu
    apply hn
    refine isUnit_iff_exists_inv.mpr ⟨π z,?_⟩
    rw [← nsmul_eq_mul,← map_nsmul,nsmul_eq_mul,hz,hπ]
  refine ⟨nt,(CharP.charP_iff_prime_eq_zero hp).mpr ?_⟩
  rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {(p:U)}))]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))

theorem trace_frob_reduction_u (W : WeierstrassCurve.Affine R) (p : ℕ)
    (hp : p.Prime) (hn : ¬ IsUnit (p:R)) :
    Nontrivial (W.CoordinateRing ⧸ (Ideal.span {(p:R)}).map (algebraMap R W.CoordinateRing)) ∧
    CharP (W.CoordinateRing ⧸ (Ideal.span {(p:R)}).map (algebraMap R W.CoordinateRing)) p := by
  let c := (CoordinateRing.basis W).coord 0
  have hc : c 1 = 1 := by
    change (CoordinateRing.basis W).repr 1 0 = 1
    rw [← show CoordinateRing.basis W 0 = 1 from CoordinateRing.basis_zero]
    rw [Module.Basis.repr_self,Finsupp.single_eq_same]
  refine trace_frob_reduction_of_add W.CoordinateRing p hp hn
    ((constantCoeff : R[X] →+* R).toAddMonoidHom.comp c.toAddMonoidHom) ?_
  change constantCoeff (c 1) = 1
  rw [hc,map_one]

theorem trace_frob_reduction_v (W : WeierstrassCurve.Affine R) (p : ℕ)
    (hp : p.Prime) (hn : ¬ IsUnit (p:R)) :
    Nontrivial (pdInfinityRing W ⧸ (Ideal.span {(p:R)}).map (algebraMap R (pdInfinityRing W))) ∧
    CharP (pdInfinityRing W ⧸ (Ideal.span {(p:R)}).map (algebraMap R (pdInfinityRing W))) p := by
  obtain ⟨f,_⟩ := pdInfOrigin W
  exact trace_frob_reduction_of_add _ p hp hn f.toLinearMap.toAddMonoidHom (map_one f)

end Q484.Crystal


