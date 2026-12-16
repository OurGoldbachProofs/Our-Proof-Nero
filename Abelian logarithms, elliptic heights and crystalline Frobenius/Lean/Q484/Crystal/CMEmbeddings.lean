import Q484.Crystal.QuadraticFamily

namespace Q484.Crystal

open Polynomial

theorem quadratic_embeddings {F : Type*} [Field F] [CharZero F] [Algebra ℚ F]
    (d : {d : ℤ // d < 0}) (z : F) (hz : z ^ 2 = (d.val : F)) :
    ∃ σ τ : quadraticField d →ₐ[ℚ] F, σ ≠ τ := by
  have lift (x : F) (hx : x ^ 2 = (d.val : F)) :
      ∃ σ : quadraticField d →ₐ[ℚ] F, σ (quadraticRoot d) = x := by
    have h : aeval x (quadraticPoly d.val) = 0 := by
      rw [quadraticPoly,map_sub,map_pow,aeval_X,aeval_C,map_intCast,hx,sub_self]
    refine ⟨AdjoinRoot.liftAlgHom (quadraticPoly d.val) (Algebra.ofId ℚ F) x h, ?_⟩
    change Polynomial.eval₂ (algebraMap ℚ F) x X = x
    simp
  obtain ⟨σ,hs⟩ := lift z hz
  obtain ⟨τ,ht⟩ := lift (-z) (by rw [neg_sq,hz])
  refine ⟨σ,τ,?_⟩
  rintro rfl
  have he := hs.symm.trans ht
  have hzero : z = 0 := by
    have h2 : (2 : F) * z = 0 := by rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp he
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  rw [hzero,zero_pow (by decide : 2 ≠ 0)] at hz
  exact d.property.ne (by exact_mod_cast hz.symm)

end Q484.Crystal




