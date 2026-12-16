import Q484.Rank.RationalAction
import Q484.Rank.Tensor

namespace Q484.Rank
open Q484.Geometry
open scoped CategoryTheory.MonObj

theorem endRing_zero_of_evaluation (A : AbelianVariety ℚ) (K : Type)
    [Field K] [Algebra ℚ K]
    (hfin : ∀ s : endRing A K, s ≠ 0 → Finite (s.val : A.pointsOver K →+ A.pointsOver K).ker)
    (x : A.points) (hx : rationalTensor A.points x ≠ 0) :
    letI := rationalPointModule A K
    ∀ s : endRing A K, rationalTensor A.points (s • x) = 0 → s = 0 := by
  letI := rationalPointModule A K
  refine fun s he => ?_
  by_contra hs
  obtain ⟨a, ha, hz⟩ := (rationalTensor_eq_zero_iff _).mp he
  let f : A.pointsOver K →+ A.pointsOver K := s.val
  let _ : Finite f.ker := hfin s hs
  have hk : A.extend K (a • x) ∈ f.ker := by
    rw [AddMonoidHom.mem_ker, map_zsmul, map_zsmul]
    change a • s.val (A.extend K x) = 0
    rw [← extend_rationalPoint_smul A K s x, ← map_zsmul, hz, map_zero]
  let z : f.ker := ⟨_, hk⟩
  have kill : Nat.card f.ker • z = 0 :=
    addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_dvd_natCard z)
  have ht := congrArg f.ker.subtype kill
  rw [map_nsmul, map_zero] at ht
  apply hx
  apply (rationalTensor_eq_zero_iff x).mpr
  have hp : 0 < Nat.card f.ker := Nat.card_pos
  refine ⟨(Nat.card f.ker : ℤ) * a, mul_ne_zero (by exact_mod_cast hp.ne') ha, ?_⟩
  rw [mul_smul, natCast_zsmul]
  apply A.extend_injective K
  rw [map_nsmul, map_zero]
  exact ht

end Q484.Rank
