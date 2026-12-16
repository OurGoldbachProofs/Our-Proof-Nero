import Q484.Curve.SigmaFieldGeneric

namespace Q484.Curve

variable {F L : Type*} [Field F] [Field L] [Algebra F L] {g m n a : ℕ}

private theorem sigma_basis_expand (x : Fin g → F) :
    x = ∑ k, x k • Pi.single k (1 : F) := by
  funext i
  simp [Finset.sum_apply,Pi.single_apply]

theorem sigma_extend_multiplier
    (p : (Fin g → F) →ₗ[F] Matrix (Fin n) (Fin a) F)
    (u : Module.End F (Fin g → F))
    (pL : (Fin g → L) →ₗ[L] Matrix (Fin n) (Fin a) L)
    (uL : Module.End L (Fin g → L))
    (hp : ∀ k r c, pL (Pi.single k 1) r c = algebraMap F L (p (Pi.single k 1) r c))
    (hu : ∀ k l, uL (Pi.single k 1) l = algebraMap F L (u (Pi.single k 1) l))
    (C : Matrix (Fin n) (Fin n) F) (hC : ∀ x, p (u x) = C * p x)
    (v : Fin g → L) : pL (uL v) = C.map (algebraMap F L) * pL v := by
  have hs (k : Fin g) :
      pL (uL (Pi.single k 1)) = C.map (algebraMap F L) * pL (Pi.single k 1) := by
    have he : pL (uL (Pi.single k 1)) = (p (u (Pi.single k 1))).map (algebraMap F L) := by
      rw [sigma_basis_expand (uL (Pi.single k 1)),sigma_basis_expand (u (Pi.single k 1))]
      ext r c
      simp only [map_sum,map_smul,Matrix.map_apply,Matrix.sum_apply,Matrix.smul_apply,
        smul_eq_mul,map_mul,hp,hu]
    rw [he,hC]
    ext r c
    simp only [Matrix.map_apply,Matrix.mul_apply,map_sum,map_mul,hp]
  rw [sigma_basis_expand v]
  simp only [map_sum,map_smul,Matrix.mul_sum,Matrix.mul_smul,hs]

theorem sigma_field_criterion [Infinite F]
    (p : (Fin g → F) →ₗ[F] Matrix (Fin n) (Fin a) F)
    (u : Fin m → Module.End F (Fin g → F))
    (pL : (Fin g → L) →ₗ[L] Matrix (Fin n) (Fin a) L)
    (uL : Fin m → Module.End L (Fin g → L))
    (hp : ∀ k r c, pL (Pi.single k 1) r c = algebraMap F L (p (Pi.single k 1) r c))
    (hu : ∀ j k l, uL j (Pi.single k 1) l = algebraMap F L (u j (Pi.single k 1) l))
    (v : Fin m → Fin g → L)
    (hv : AlgebraicIndependent F (fun t : Fin m × Fin g => v t.1 t.2))
    (surj : Function.Surjective p) (dim : m*n < a) :
    (∀ r, pL (∑ j, uL j (v j)) r ∈
      Submodule.span L (Set.range fun i => generalSigmaStack pL v i)) ↔
      ∀ j, ∃ C : Matrix (Fin n) (Fin n) F, ∀ x, p (u j x) = C * p x := by
  constructor
  · intro h j
    exact general_sigma_coefficient_rows p (fun i => p.comp (u i)) surj dim
      (sigma_field_generic p u pL uL hp hu v hv h) j
  · intro h r
    have he : pL (∑ j, uL j (v j)) r = ∑ j, pL (uL j (v j)) r := by
      funext c
      rw [map_sum,Matrix.sum_apply,Finset.sum_apply]
    rw [he]
    refine Submodule.sum_mem _ fun j _ => ?_
    obtain ⟨C,hC⟩ := h j
    rw [sigma_extend_multiplier p (u j) pL (uL j) hp (hu j) C hC]
    have hr : (C.map (algebraMap F L) * pL (v j)) r =
        ∑ i, algebraMap F L (C r i) • pL (v j) i := by
      funext c
      simp only [Matrix.mul_apply,Matrix.map_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    rw [hr]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨(j,i),rfl⟩)

end Q484.Curve
