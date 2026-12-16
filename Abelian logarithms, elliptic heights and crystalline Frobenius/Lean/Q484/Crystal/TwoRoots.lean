import Q484.Crystal.TwoCM

namespace Q484.Crystal

open Module Polynomial

/-- A single quadratic relation survives specialization. The two
specialization maps on the entire generic endomorphism ring are not needed. -/
theorem no_common_quadratic {K L : Type*} [Field K] [Field L] [Algebra ℚ K] [Algebra ℚ L]
    (hk : finrank ℚ K = 2) (hl : finrank ℚ L = 2)
    (hne : ¬ Nonempty (K ≃ₐ[ℚ] L))
    (p : Polynomial ℚ) (hp : Irreducible p) (hd : p.natDegree = 2)
    (x : K) (y : L) (hx : aeval x p = 0) (hy : aeval y p = 0) : False := by
  let : Fact (Irreducible p) := ⟨hp⟩
  let f : AdjoinRoot p →ₐ[ℚ] K := AdjoinRoot.liftAlgHom p (Algebra.ofId ℚ K) x hx
  let g : AdjoinRoot p →ₐ[ℚ] L := AdjoinRoot.liftAlgHom p (Algebra.ofId ℚ L) y hy
  obtain ⟨q, hq⟩ := twoCM_scalar f g f.injective g.injective hk hl hne (AdjoinRoot.root p)
  have hh : p ∣ X - C q := by
    apply AdjoinRoot.mk_eq_zero.mp
    rw [map_sub]
    change AdjoinRoot.root p - algebraMap ℚ (AdjoinRoot p) q = 0
    exact sub_eq_zero.mpr hq
  have he := natDegree_le_of_dvd hh (X_sub_C_ne_zero q)
  rw [hd, natDegree_X_sub_C] at he
  omega

end Q484.Crystal

