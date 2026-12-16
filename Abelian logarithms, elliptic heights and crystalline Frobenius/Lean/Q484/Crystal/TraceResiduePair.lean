import Q484.Crystal.TraceRegular

namespace Q484.Crystal
open PowerSeries
variable {L U : Type*} [Field L] [Field U] [Algebra L U]

private theorem trace_coe_const (b : L) :
    algebraMap (PowerSeries L) (LaurentSeries L) (C b) =
      algebraMap L (LaurentSeries L) b := by
  change ((C b : PowerSeries L) : LaurentSeries L) = _
  ext i
  rw [PowerSeries.coeff_coe, LaurentSeries.algebraMap_apply, HahnSeries.C_apply]
  by_cases hi : i = 0
  · subst i
    simp
  · rw [HahnSeries.coeff_single_of_ne (by omega)]
    split_ifs
    · rfl
    · simp [PowerSeries.coeff_C, hi]

theorem trace_residue_pair (R : Subalgebra L U) (u v : R)
    (hR : R = Algebra.adjoin L ({(u : U),(v : U)} : Set U))
    (f : U →ₐ[L] LaurentSeries L) (g : R →ₐ[L] L)
    (hu : ∃ w : PowerSeries L, algebraMap (PowerSeries L) (LaurentSeries L) w = f u ∧
      constantCoeff w = g u)
    (hv : ∃ w : PowerSeries L, algebraMap (PowerSeries L) (LaurentSeries L) w = f v ∧
      constantCoeff w = g v) (a : R) :
    (f a).coeff 0 = g a ∧ 0 ≤ (f a).order := by
  let S : Subalgebra L R := {
    carrier := {b | ∃ w : PowerSeries L, algebraMap (PowerSeries L) (LaurentSeries L) w = f b ∧
      constantCoeff w = g b}
    algebraMap_mem' := by
      intro b
      exact ⟨C b, by rw [trace_coe_const]; exact (f.commutes b).symm, by simp⟩
    zero_mem' := ⟨0,by simp,by simp⟩
    one_mem' := ⟨1,by simp,by simp⟩
    add_mem' := by
      rintro b c ⟨s,hs,hb⟩ ⟨t,ht,hc⟩
      exact ⟨s+t,by rw [map_add,hs,ht]; exact (map_add f (b : U) (c : U)).symm,by simp [hb,hc]⟩
    mul_mem' := by
      rintro b c ⟨s,hs,hb⟩ ⟨t,ht,hc⟩
      exact ⟨s*t,by rw [map_mul,hs,ht]; exact (map_mul f (b : U) (c : U)).symm,by simp [hb,hc]⟩
  }
  have le : R ≤ S.map R.val := by
    conv_lhs => rw [hR]
    apply Algebra.adjoin_le
    intro b hb
    rcases Set.mem_insert_iff.mp hb with rfl|hb
    · exact ⟨u,hu,rfl⟩
    · obtain rfl := Set.mem_singleton_iff.mp hb
      exact ⟨v,hv,rfl⟩
  obtain ⟨b,hb,he⟩ := le a.property
  have hba : b = a := Subtype.ext he
  subst b
  obtain ⟨w,hw,hc⟩ := hb
  rw [← hw]
  change ((w : LaurentSeries L).coeff 0 = g a ∧ 0 ≤ (w : LaurentSeries L).order)
  constructor
  · simpa [PowerSeries.coeff_coe] using hc
  · rw [trace_order_regular]
    intro i hi
    simp [PowerSeries.coeff_coe,hi]

end Q484.Crystal

