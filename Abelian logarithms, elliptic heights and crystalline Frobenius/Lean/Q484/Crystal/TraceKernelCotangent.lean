import Mathlib

namespace Q484.Crystal
universe u

/-- Formal unramifiedness at the identity, tested only on the first neighbourhood,
forces the augmentation ideal to equal its square. -/
theorem trace_kernel_cotangent {k : Type*} {D : Type u} [Field k] [CommRing D] [Algebra k D]
    (η : D →ₐ[k] k)
    (unramified : ∀ (T : Type u) [CommRing T] [Algebra k T] (I : Ideal T), I^2 = ⊥ →
      ∀ x : D →ₐ[k] T, (∀ r, x r - algebraMap k T (η r) ∈ I) →
      x = (Algebra.ofId k T).comp η) :
    RingHom.ker η = (RingHom.ker η)^2 := by
  let J := RingHom.ker η
  let q := Ideal.Quotient.mkₐ k (J^2)
  let I := J.map q.toRingHom
  have nil : I^2 = ⊥ := by
    unfold I
    rw [← Ideal.map_pow]
    apply le_bot_iff.mp
    apply Ideal.map_le_iff_le_comap.mpr
    intro r hr
    change Ideal.Quotient.mk (J^2) r = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hr
  have same (r : D) : q r - algebraMap k (D ⧸ J^2) (η r) ∈ I := by
    rw [← q.commutes,← map_sub]
    apply Ideal.mem_map_of_mem
    change η (r - algebraMap k D (η r)) = 0
    rw [map_sub,η.commutes]
    exact sub_self _
  have hq := unramified (D ⧸ J^2) I nil q same
  apply le_antisymm
  · intro r hr
    change η r = 0 at hr
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q r = 0
    rw [hq,AlgHom.comp_apply,hr,map_zero]
  · exact Ideal.pow_le_self (by decide)

end Q484.Crystal


