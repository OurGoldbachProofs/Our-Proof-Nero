import Q484.Crystal.Submodel

namespace Q484.Crystal

open Polynomial

/-- A single finitely generated subalgebra for any finite list of
polynomials, together with an arbitrary finite set of older coefficients.
The variables themselves need not form a finite type. -/
theorem witness_model (k : Type*) [Field k] {L ι σ : Type*} [CommRing L]
    [Algebra k[X] L] [Finite ι] (s : Finset L) (T : ι → MvPolynomial σ L) :
    ∃ B : Subalgebra k[X] L, Algebra.FiniteType k[X] B ∧ (∀ x ∈ s, x ∈ B) ∧
      ∃ U : ι → MvPolynomial σ B,
        ∀ i, MvPolynomial.map B.val.toRingHom (U i) = T i := by
  classical
  let := Fintype.ofFinite ι
  let all := s ∪ Finset.univ.biUnion (fun i => (T i).coeffs)
  let B := Algebra.adjoin k[X] (↑all : Set L)
  have inc : ∀ x ∈ all, x ∈ B := fun _ hx => Algebra.subset_adjoin hx
  refine ⟨B, Algebra.FiniteType.adjoin_of_finite (Finset.finite_toSet all),
    fun x hx => inc x (Finset.mem_union_left _ hx), ?_⟩
  have mem (i : ι) (d : σ →₀ ℕ) (hd : d ∈ (T i).support) :
      (T i).coeff d ∈ B := by
    apply inc
    apply Finset.mem_union_right
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_image.mpr ⟨d,hd,rfl⟩⟩
  let U (i : ι) := ∑ d ∈ (T i).support.attach,
    MvPolynomial.monomial d.val (⟨(T i).coeff d.val, mem i d.val d.property⟩ : B)
  refine ⟨U,fun i => ?_⟩
  unfold U
  rw [map_sum]
  simp only [MvPolynomial.map_monomial, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    Subalgebra.coe_val]
  exact (Finset.sum_attach (T i).support
    (fun d => MvPolynomial.monomial d ((T i).coeff d))).trans
      (MvPolynomial.as_sum (T i)).symm

end Q484.Crystal
