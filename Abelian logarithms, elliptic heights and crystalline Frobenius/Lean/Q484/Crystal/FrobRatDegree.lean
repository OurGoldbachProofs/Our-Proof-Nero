import Q484.Crystal.FrobParameter

namespace Q484.Crystal

open Polynomial

theorem frob_rat_finrank (k : Type*) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p] :
    Module.finrank (frobenius (RatFunc k) p).fieldRange (RatFunc k) = p := by
  let S := (frobenius (RatFunc k) p).fieldRange
  let E : IntermediateField k (RatFunc k) :=
    { carrier := S
      zero_mem' := S.zero_mem
      one_mem' := S.one_mem
      add_mem' := fun ha hb => S.add_mem ha hb
      mul_mem' := fun ha hb => S.mul_mem ha hb
      inv_mem' := fun _ ha => S.inv_mem ha
      algebraMap_mem' := by
        intro c
        obtain ⟨d, hd⟩ := surjective_frobenius k p c
        refine ⟨algebraMap k (RatFunc k) d, ?_⟩
        change (algebraMap k (RatFunc k) d) ^ p = _
        rw [← map_pow]
        exact congrArg (algebraMap k (RatFunc k)) hd }
  let t : E := ⟨RatFunc.X ^ p, RatFunc.X, rfl⟩
  have hp := (Fact.out : p.Prime)
  have hirr : Irreducible (X ^ p - C t) := by
    apply irreducible_X_pow_sub_C_of_prime hp
    intro b hb
    have h : (b.val : RatFunc k) ^ p = RatFunc.X ^ p :=
      by
        have hmap := congrArg (algebraMap E (RatFunc k)) hb
        rw [map_pow] at hmap
        exact hmap
    have he : b.val = RatFunc.X := (frobenius (RatFunc k) p).injective h
    obtain ⟨z, hz⟩ := (show b.val ∈ S from b.property)
    exact ratFunc_pow_ne_X z hp.one_lt (hz.trans he)
  have hm : (X ^ p - C t).Monic := monic_X_pow_sub_C t hp.ne_zero
  have hz : aeval (RatFunc.X : RatFunc k) (X ^ p - C t) = 0 := by
    rw [map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero]
    rfl
  have hi : IsIntegral E (RatFunc.X : RatFunc k) := ⟨_, hm, hz⟩
  change Module.finrank E (RatFunc k) = p
  rw [← (RatFunc.IntermediateField.adjoinXEquiv E).toLinearEquiv.finrank_eq,
    IntermediateField.adjoin.finrank hi, ← minpoly.eq_of_irreducible_of_monic hirr hz hm,
    natDegree_X_pow_sub_C]

end Q484.Crystal
