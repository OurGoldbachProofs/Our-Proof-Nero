import Q484.Crystal.PDCoordinate
import Q484.Crystal.PDLeibniz

namespace Q484.Crystal
open KaehlerDifferential
noncomputable section
variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

theorem pdDeriv_p_dvd (p : ℕ) (hp : p.Prime) (d : Derivation R A A)
    (x : A) (hx : d x = 1) (gen : ∀ w : Ω[A⁄R], ∃ c : A, c • D R A x = w)
    (y : A) : (p : A) ∣ (d.toLinearMap ^ p) y := by
  let I := Ideal.span ({(p : A)} : Set A)
  let q := Ideal.Quotient.mkₐ R I
  have hq : q (p : A) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  let δ : Derivation R A (A ⧸ I) := Derivation.mk'
    (q.toLinearMap.comp (d.toLinearMap ^ p)) (by
      intro u v
      rw [Algebra.smul_def,Algebra.smul_def]
      change q ((d.toLinearMap ^ p) (u*v)) =
        q u * q ((d.toLinearMap ^ p) v) + q v * q ((d.toLinearMap ^ p) u)
      obtain ⟨z,hz⟩ := pdLeibniz p hp d u v
      rw [hz,map_add,map_add,map_mul,map_mul,map_mul,hq,zero_mul,add_zero])
  have hδ : δ x = 0 := by
    change q ((d.toLinearMap ^ p) x) = 0
    obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le hp.two_le
    have he : p = m + 1 + 1 := by omega
    rw [he,pow_succ,mul_apply_eq_comp,pow_succ,mul_apply_eq_comp]
    change q ((d.toLinearMap ^ m) (d (d x))) = 0
    rw [hx,Derivation.map_one_eq_zero,map_zero,map_zero]
  have he : δ y = 0 := by
    obtain ⟨c,hc⟩ := gen (D R A y)
    rw [← δ.liftKaehlerDifferential_comp_D y,← hc,map_smul,
      δ.liftKaehlerDifferential_comp_D,hδ,smul_zero]
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp
    (show Ideal.Quotient.mk I ((d.toLinearMap ^ p) y) = 0 from he))

theorem pdDeriv_pow_dvd (p : ℕ) (hp : p.Prime) (d : Derivation R A A)
    (x : A) (hx : d x = 1) (gen : ∀ w : Ω[A⁄R], ∃ c : A, c • D R A x = w)
    (a : ℕ) (y : A) : (p : A) ^ a ∣ (d.toLinearMap ^ (p*a)) y := by
  induction a generalizing y with
  | zero => simp
  | succ a ih =>
    obtain ⟨z,hz⟩ := pdDeriv_p_dvd p hp d x hx gen y
    obtain ⟨t,ht⟩ := ih z
    refine ⟨t,?_⟩
    rw [Nat.mul_succ,pow_add,mul_apply_eq_comp,hz,← nsmul_eq_mul,map_nsmul,
      nsmul_eq_mul,ht,pow_succ']
    exact (mul_assoc _ _ _).symm

theorem pdDeriv_nilpotent (p : ℕ) (hp : p.Prime) (a : ℕ) (ha : (p : A) ^ a = 0)
    (d : Derivation R A A) (x : A) (hx : d x = 1)
    (gen : ∀ w : Ω[A⁄R], ∃ c : A, c • D R A x = w) :
    d.toLinearMap ^ (p*a) = 0 := by
  apply LinearMap.ext
  intro y
  obtain ⟨t,ht⟩ := pdDeriv_pow_dvd p hp d x hx gen a y
  change (d.toLinearMap ^ (p*a)) y = 0
  rw [ht,ha,zero_mul]

end
end Q484.Crystal

